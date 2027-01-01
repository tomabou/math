import FastLDMI.Execution.Boundary.Page

/-! # Initialization of signed weights, masks and dual prices -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}
variable [Field K] [DecidableEq K]
open Script
variable (p)

def decode (l : ℤ) (c : I → ℤ) : Script p (I → ℤ) :=
  table p.cfg.right fun j => do
    let x ← get c j
    let y ← half x
    let z ← half y
    add z l

def terminal (s : Entry.Seed m i K) : Script p (T → ℤ) :=
  table p.cfg.left fun j => do
    let t ← build (Sum.inl j : V)
    let x ← get s.prices t
    neg x

def fill (s : Entry.Seed m i K) (l : ℤ) (u : Arbor.Store V K) :
    Script p (Archive m i K) := do
  let active ← mask p.cfg.left (fun _ => truth true)
  let b ← terminal p s
  let marks ← table p.cfg.right (fun _ => build (Scaling.Mark.mk l none))
  let o ← mask p.cfg.right (fun _ => truth false)
  let v ← mask p.cfg.right (fun _ => truth true)
  let h ← build (Tier.Record.mk o v 0)
  let f ← build (Install.Snapshot.mk h .empty u)
  build (Memory.mk active b marks f)

theorem decode_eq (l : ℤ) (c : I → ℤ) :
    Same (decode p l c) (decodeDigits p.cfg.right l c) := by
  unfold decode decodeDigits decodeEntry
  apply Same.table
  intro
  refine Same.seq (Same.get _ _) fun _ => ?_
  refine Same.seq (Same.half _) fun _ => ?_
  refine Same.seq (Same.half _) fun _ => ?_
  exact Same.add _ _

theorem terminal_eq (s : Entry.Seed m i K) :
    Same (terminal p s) (terminalPrice p.cfg.left s) := by
  unfold terminal terminalPrice
  apply Same.table
  intro
  refine Same.seq (Same.build _) fun _ => ?_
  refine Same.seq (Same.get _ _) fun _ => ?_
  exact Same.neg _

theorem fill_eq (s : Entry.Seed m i K) (l : ℤ) (u : Arbor.Store V K) :
    Same (fill p s l u) (fillMemory p.cfg.left p.cfg.right s l u) := by
  unfold fill fillMemory
  apply Same.seq
  · apply Same.mask
    exact fun _ => ⟨rfl,rfl⟩
  intro
  refine Same.seq (terminal_eq _ _) fun _ => ?_
  apply Same.seq
  · apply Same.table
    exact fun _ => Same.build _
  intro
  iterate 2
    apply Same.seq
    · apply Same.mask
      exact fun _ => ⟨rfl,rfl⟩
    intro
  refine Same.seq (Same.build _) fun _ => ?_
  refine Same.seq (Same.build _) fun _ => ?_
  exact Same.build _

end
end FastLDMI.Boundary
