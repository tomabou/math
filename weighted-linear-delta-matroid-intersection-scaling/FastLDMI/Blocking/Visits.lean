import FastLDMI.MM.Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A tabulation whose iterations have different running times. -/

namespace FastLDMI.Blocking.Root
open MM

variable {A : Type} {n : ℕ}

theorem visit_sum (t : Fin n → ℕ) (xs : List (Fin n)) :
    visits t xs = 1 + xs.foldr (fun i a => t i + 3 + a) 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [visits,List.foldr_cons,ih]
    omega

theorem tabulate_vary (f : Fin n → Result A) :
    tabulate (Bound.given n) f =
      ⟨fun i => (f i).value,3 + ∑ i, ((f i).cost + 3)⟩ := by
  rw [show (∑ i, ((f i).cost + 3)) = total (fun i => (f i).cost + 3) from (total_eq _).symm]
  have h := tabulate_eq (Bound.given n) (fun i => (f i).value) (fun i => (f i).cost)
  rw [visit_sum,← Nat.add_assoc] at h
  exact h

end FastLDMI.Blocking.Root
