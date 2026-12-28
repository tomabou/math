import GMP.Graph
import GMP.Distance

/-!
# A cap of one at the switch to small tables

The bound uses the same lower length invariant as the solver.
The arithmetic of the two sizes is independent of the grouped-star
construction that attains the bound in the paper.
-/

namespace GMP.NearCapacity

/-- Each success at or above this length spends one unit of deficit.
For a graph the last row in the incidence bound can be omitted. -/
theorem bound {v m ℓ : ℕ} {G : Instance (Fin v) (Fin m)} {I J : UMP.Selection m}
    (atEntry : Lower G.matrix J ℓ) (target : G.Feasible I) :
    I.card - J.card ≤ (v - 1) / (ℓ + 1) := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos ℓ)]
  refine (atEntry.deficit ((G.feasible_iff_independent I).mp target)).trans ?_
  by_cases empty : I.card = 0
  · simp [empty]
  have ne : (Instance.positions I).Nonempty := by
    rw [← Finset.card_pos, Instance.card_positions]
    omega
  have strict := G.card_lt_touched ne (G.independent_of_forest target)
  have upper : (G.touched (Instance.positions I)).card ≤ v := by
    simpa using (G.touched (Instance.positions I)).card_le_univ
  rw [Instance.card_positions] at strict
  omega

/-- For x ≥ 8 the same quotient occurs at both adjacent sizes.
The quotient also holds for odd x. -/
theorem quota {x v : ℕ} (hx : 8 ≤ x)
    (size : v = 2 * x * x ∨ v = 2 * x * x + 1) :
    (v - 1) / (x + 2) = 2 * x - 4 := by
  have base : (2 * x - 4) * (x + 2) + 8 = 2 * x * x := by
    have h : (2 * x - 4 + 4) * (x + 2) = 2 * x * (x + 2) := by
      rw [Nat.sub_add_cancel (by omega : 4 ≤ 2 * x)]
    rw [Nat.add_mul, Nat.mul_add (2 * x) x 2] at h
    omega
  have pos : 0 < x + 2 := by omega
  have lower : 2 * x - 4 ≤ (v - 1) / (x + 2) := by
    rw [Nat.le_div_iff_mul_le pos]
    omega
  have upper : ¬ 2 * x - 4 + 1 ≤ (v - 1) / (x + 2) := by
    rw [Nat.le_div_iff_mul_le pos, Nat.add_mul, Nat.one_mul]
    omega
  omega

end GMP.NearCapacity

