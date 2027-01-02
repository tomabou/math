import NR15.Flag.OrderedBasis
import Mathlib.Order.Lex

/-! Converting linear keys to bounded natural ranks.
This proof-level ordering may be refined on ties. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open Finset
open scoped Classical
variable {I K : Type} [Fintype I] [LinearOrder K]
  {f : I → K} {i j : I}

def reverse (f : I → K) (i : I) :=
  (univ.filter fun j => f i < f j).card

theorem reverse_lt : reverse f i < reverse f j ↔ f j < f i := by
  constructor
  · intro h
    by_contra! q
    exact h.not_ge (card_le_card (fun k a =>
      mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt q (mem_filter.mp a).2⟩))
  intro g
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro k a
    exact mem_filter.mpr ⟨mem_univ _,g.trans (mem_filter.mp a).2⟩
  intro r
  exact lt_irrefl _ (mem_filter.mp (r (mem_filter.mpr ⟨mem_univ i,g⟩))).2

theorem reverse_inj (e : Function.Injective f) : Function.Injective (reverse f) := by
  intro i j t
  exact e (le_antisymm (le_of_not_gt fun d => (reverse_lt.mpr d).ne t)
    (le_of_not_gt fun d => (reverse_lt.mpr d).ne t.symm))

end NR15.Flag.Ordered
