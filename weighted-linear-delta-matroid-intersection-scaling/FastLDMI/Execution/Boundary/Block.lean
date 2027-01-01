import FastLDMI.Execution.Boundary.Correct
import FastLDMI.Audit.CallTree.Ledger
import FastLDMI.Audit.CallTree.Services

/-! # Eliminating the local calculation constructor from the expanded alphabet -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000

variable {A B K : Type} {m i : ℕ} [Field K] [DecidableEq K]
variable {p : Bank m i K}

/-- Local calculations have been replaced by their instruction tape.
Service calls retain their input, result and execution derivation in Job. -/
inductive Op (m i : ℕ) (K : Type) : Type 1 where
  | basic (u : Simple)
  | instruction (u : Line m i K)
  | service (j : Job)

abbrev Stream (m i : ℕ) (K : Type) := List (Op m i K)

def cost (p : Bank m i K) : Op m i K → ℕ
  | .basic _ => 1
  | .instruction u => ticks p u
  | .service j => j.ticks

def total (p : Bank m i K) (t : Stream m i K) := (t.map (cost p)).sum

def call : Op m i K → Option Job
  | .service j => some j
  | _ => none

def basic : Op m i K → Option Simple
  | .basic u => some u
  | _ => none

inductive Block (p : Bank m i K) : Piece → Stream m i K → Prop where
  | unit {e u} (h : simple e = some u) : Block p e [.basic u]
  | localRun {A : Type} {q : Pulse A} {x : Script p A} (h : Expand p q x) :
      Block p (.calc q) (x.tape.map Op.instruction)
  | service {U F : Type} {op : Scaling.Task U F} {x : U} (ok : Service p op)
      (d : Paid op x) : Block p (.task op x d) [.service ⟨U,F,op,x,d⟩]

theorem block {e : Piece} (a : e.recognized (Origin p)) (b : e.named (Service p)) :
    ∃ t, Block p e t := by
  cases e with
  | reduction u => exact ⟨_,.unit (u:=.reduction u) rfl⟩
  | digit u => exact ⟨_,.unit (u:=.digit u) rfl⟩
  | step u => exact ⟨_,.unit (u:=.control u) rfl⟩
  | «calc» u =>
    obtain ⟨_,v⟩ := available (q:=u) a
    exact ⟨_,.localRun v⟩
  | task _ _ d => exact ⟨_,.service b d⟩

theorem total_local (s : Tape m i K) :
    total p (s.map Op.instruction) = elapsed p s := by
  unfold total elapsed
  rw [List.map_map]
  rfl

theorem Block.exact {e : Piece} {t : Stream m i K} (b : Block p e t) :
    total p t = e.ticks := by
  cases b with
  | unit h =>
    cases e <;> simp [simple] at h
    all_goals rfl
  | @localRun _ _ x h =>
    rw [total_local]
    exact h.same.clock
  | service _ _ =>
    change _ + 0 = _
    rfl

end
end FastLDMI.Boundary
