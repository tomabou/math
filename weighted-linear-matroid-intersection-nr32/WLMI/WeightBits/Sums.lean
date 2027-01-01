import WLMI.WeightBits.Propagation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Card

/-! # Finite sums and products on rational common denominators -/

namespace WLMI.WeightBits

variable {ι : Type*} {d b : ℕ} {f : ι → ℚ}

theorem AtDen.sum_finset (s : Finset ι) (h : ∀ i ∈ s, AtDen d b (f i)) :
    AtDen d (b + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact AtDen.zero ..
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← Nat.add_assoc]
    exact ((h i (Finset.mem_insert_self ..)).mono (Nat.le_add_right ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem AtDen.sum [Fintype ι] (h : ∀ i, AtDen d b (f i)) :
    AtDen d (b + Fintype.card ι) (∑ i, f i) :=
  AtDen.sum_finset Finset.univ (fun i _ => h i)

end WLMI.WeightBits
