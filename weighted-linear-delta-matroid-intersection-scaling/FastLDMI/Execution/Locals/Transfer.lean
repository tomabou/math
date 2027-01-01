import FastLDMI.Execution.Locals.Installed
import FastLDMI.Execution.Locals.Exact

/-! # Local results and times from finite derivations of the closed syntax -/

open LDMI
namespace FastLDMI.Locals
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry Boundary
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 320000

variable {Γ Δ E A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "TreeStore" => Arbor.Store V K
local notation "Snap" => Install.Snapshot T I K
local notation "SceneT" => Scene T I K W
variable {p : Bank m i K}

variable [Field K] [DecidableEq K]
variable {q : Pulse A} {c : Plan m i K Γ A} {x : Γ}
    {y : A} {l : Tape m i K}

/-- Neither the answer nor a proposed duration is part of the
instruction selection in Stored. -/
def Executes (p : Bank m i K) (q : Pulse A) (y : A) (l : Tape m i K) :=
  ∃ (Γ : Type) (x : Γ) (f : Plan m i K Γ A), Stored p q x f ∧ f.Exec p x y l

theorem follows (h : Stored p q x c) (d : c.Exec p x y l) :
    y = q.val ∧ elapsed p l = q.time := by
  obtain ⟨rfl,rfl⟩ := (c.exact p _ _ _).mp d
  exact ⟨h.expand.same.val,h.expand.same.clock⟩

theorem fixed (h : Stored p q x c) :
    (∃! r : A × Tape m i K, c.Exec p x r.1 r.2) ∧
      ∀ v t, c.Exec p x v t → v = q.val ∧ elapsed p t = q.time :=
  ⟨c.terminates p x,fun _ _ => follows h⟩

theorem total (h : Origin p q) :
    ∃ l, Executes p q q.val l ∧ elapsed p l = q.time := by
  obtain ⟨s,d⟩ := Boundary.available h
  obtain ⟨Γ,x,f,a,e⟩ := installed d
  refine ⟨s.tape,⟨Γ,x,f,a,?_⟩,d.same.clock⟩
  rw [Plan.exact,e]
  exact ⟨d.same.val.symm,rfl⟩

theorem iff_expand :
    Executes p q y l ↔ ∃ s : Script p A, Expand p q s ∧ y = s.value ∧ l = s.tape := by
  constructor
  · rintro ⟨Γ,x,f,a,h⟩
    exact ⟨_,a.expand,(f.exact p _ _ _).mp h⟩
  · rintro ⟨s,h,rfl,rfl⟩
    obtain ⟨Γ,x,f,a,rfl⟩ := installed h
    exact ⟨Γ,x,f,a,(f.exact p _ _ _).mpr ⟨rfl,rfl⟩⟩

end
end FastLDMI.Locals
