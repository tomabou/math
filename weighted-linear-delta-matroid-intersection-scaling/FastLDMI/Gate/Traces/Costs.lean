import FastLDMI.Gate.Traces.Items

/-! # Disjoint accounting of the non-desk work and the child transitions -/
open Matrix LDMI
namespace FastLDMI.Gate.Traces
open Global Global.Finder Polar Bundle Arms Arbor Small Redo
open Platter.Concrete (Settings)
open Gate.View (Flow)
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false

variable {V K A B : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {d : Settings V K}

theorem bill_append (d : Settings V K) (l r : Log V K) :
    bill d (l ++ r) = bill d l + bill d r := by
  simp [bill]

theorem bill_cons (d : Settings V K) (c : Control) (r : Log V K) :
    bill d (.control c :: r) = c.ticks + bill d r := by
  simp [bill,Item.ticks]

theorem issued_append (l r : Log V K) :
    issued (l ++ r) = issued l ++ issued r := List.filterMap_append

theorem issued_cons (c : Control) (l : Log V K) : issued (.control c :: l) = issued l :=
  rfl

theorem Valid.append {l r : Log V K} (a : Valid d l) (b : Valid d r) :
    Valid d (l ++ r) := by
  intro x h
  rw [issued_append,List.mem_append] at h
  exact h.elim (a x) (b x)

theorem Valid.cons {l : Log V K} (a : Valid d l) (c : Control) :
    Valid d (.control c :: l) := a

theorem split (d : Settings V K) (l : Log V K) :
    bill d l = overhead d l + ((issued l).map Child.charge).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;>
      simp only [bill,overhead,issued,List.map_cons,List.sum_cons,List.filterMap_cons,
        Item.pick,Item.ticks,Item.localFee] at ih ⊢ <;> omega

theorem fixed_total (l : List (Child V K)) :
    (l.map Child.charge).sum = 31*l.length + (l.map Child.time).sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Child.charge] at ih ⊢
    omega

end
end FastLDMI.Gate.Traces
