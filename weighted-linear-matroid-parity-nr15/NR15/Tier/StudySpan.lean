import NR15.Tier.StudyPaint

/-! The all-test horizon is a sum of absolute prices and fees.
Only a linear number of additions and comparisons is needed, even
for weights of unbounded magnitude. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F} {n : ℕ}

def absolute (z : ℤ) := z.toNat + (0-z).toNat
def total (p : ℕ) (f : Mem ℤ) := NR53.scan (0:ℕ) (fun i a => a + absolute (f i)) p

theorem total_eq (p : ℕ) (f : Mem ℤ) :
    (total p f:ℤ) = ∑ i : Fin p, |f i.val| := by
  rw [Fin.sum_univ_eq_sum_range (fun i => |f i|)]
  induction p with
  | zero => simp; rfl
  | succ p ih =>
    rw [sum_range_succ,← ih]
    change (↑(total p f + absolute (f p)):ℤ) = _
    unfold absolute
    rcases le_total 0 (f p) with m|m
    · rw [abs_of_nonneg m];omega
    rw [abs_of_nonpos m];omega

theorem total_le (p : ℕ) (f : Mem ℤ) (J : Selection p) :
    |∑ i ∈ J, f i.val| ≤ (total p f:ℤ) := by
  rw [total_eq]
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _))

theorem paid_total {I : Type*} (z : I → ℕ × Mem ℤ) {T : I → ℝ}
    (b : Budget T) (l : ∀ i, ((z i).1:ℝ) ≤ T i) :
    Paid F z (fun i => total (z i).1 (z i).2) T :=
  Fixed.left.payScan (.num 0) (show Fixed F
    (fun y : ((ℕ × Mem ℤ) × ℕ) × ℕ => y.2 + absolute (y.1.1.2 y.1.2)) by circuit) z b l

abbrev due (t : Stage F) (x : Digit.Frame F) := pairFee (take t x) (costAt t x)
def budgetAt (t : Stage F) (x : Digit.Frame F) :=
  1 + total (Digit.width x) (depot x).1.1.2 + 2*total t.pairs (Digit.weights x t.array)

theorem due_bound (J : Selection t.pairs) :
    (∑ i ∈ J, due t x i) ≤ (budgetAt t x:ℤ) := by
  have e (i : Fin t.pairs) : due t x i ≤ 2 * |Digit.weights x t.array i.val| := by
    rw [t.read_charge]
    change (if i ∈ take t x then -(2*costAt t x i) else 2*costAt t x i) ≤ 2 * |costAt t x i|
    have h₁ := le_abs_self (costAt t x i)
    have h₂ := neg_le_abs (costAt t x i)
    split <;> omega
  refine (sum_le_sum (fun i _ => e i)).trans ?_
  rw [← mul_sum]
  have l := sum_le_sum_of_subset_of_nonneg (subset_univ J)
    (f:=fun i : Fin t.pairs => |Digit.weights x t.array i.val|) (fun _ _ _ => abs_nonneg _)
  rw [← total_eq] at l
  unfold budgetAt
  omega

namespace Witness
variable (b : Witness t x)

theorem peak (i : Fin b.n) : |b.price i| ≤ (budgetAt t x:ℤ) := by
  have l := total_le b.n (depot x).1.1.2 {i}
  rw [sum_singleton] at l
  exact l.trans (by unfold budgetAt Digit.width;rw [b.q.filed.length];omega)

theorem pos (t : Stage F) (x : Digit.Frame F) : 0 < budgetAt t x := by unfold budgetAt;omega

end Witness
end NR15.Tier.Study
