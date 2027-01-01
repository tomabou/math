import FastLDMI.Audit.CallTree.Folding

/-! # Exact cost of the ordered expansion -/

namespace FastLDMI.CallTree
open Envelope Reduction Reduction.Physical Numeric.Entry
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

variable {K : Type} [Field K] {n x y : ℕ} {v : Backend n x y K}


inductive Bottom (v : Backend n x y K) where
  | reduction (e : LDMI.Event)
  | scaling (o : Scaling.DigitSteps.Op)
  | nested (l : Leaf v.storage v.engine)

def Bottom.cost : Bottom v → ℕ
  | .reduction _ => 1
  | .scaling _ => 1
  | .nested l => l.ticks

def bottoms : Expanded v → List (Bottom v)
  | .reduction e => [.reduction e]
  | .scaling o => [.scaling o]
  | .first _ d => d.log.map .nested
  | .next _ d => d.log.map .nested

abbrev Forest (v : Backend n x y K) := List (Expanded v)
def forget (l : Forest v) : Whole.Tape (calls v) := l.map collapse
def leaves (l : Forest v) := l.flatMap bottoms
def total (l : Forest v) := ((leaves l).map Bottom.cost).sum

theorem bottom_eq (e : Expanded v) :
    ((bottoms e).map Bottom.cost).sum = (collapse e).cost := by
  cases e with
  | reduction | scaling => rfl
  | first | next =>
    simp only [bottoms,List.map_map]
    rfl

/-- This equality holds for every forest, with no upper bound or
well-formedness precondition imposed on its outer tape. -/
theorem total_eq (l : Forest v) : total l = Whole.ticks (forget l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (((bottoms a) ++ leaves l).map Bottom.cost).sum =
      (collapse a).cost + Whole.ticks (forget l)
    rw [List.map_append,List.sum_append,bottom_eq,←ih]
    rfl

theorem expand (l : Whole.Tape (calls v)) : ∃ f : Forest v, forget f = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨b,rfl⟩ := onto v a
    obtain ⟨f,rfl⟩ := ih
    exact ⟨b::f,rfl⟩

theorem Rigid.flat (r : Rigid v) : Function.Injective (forget (v:=v)) :=
  List.map_injective_iff.mpr r.one

theorem Rigid.expand_unique (r : Rigid v) (l : Whole.Tape (calls v)) :
    ∃! f : Forest v, forget f = l ∧ total f = Whole.ticks l := by
  obtain ⟨f,rfl⟩ := expand l
  exact ⟨f,⟨rfl,total_eq _⟩,fun _ g => r.flat g.1⟩

end
end FastLDMI.CallTree
