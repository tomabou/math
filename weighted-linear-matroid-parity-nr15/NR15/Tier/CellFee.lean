import NR15.Tier.SavePay
/-! Numerical budget for a single call. It keeps the array slicing,
repeated digit stages and terminal work as separate summands. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 SignedTerminal NR15.Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

def branchWork (σ : ℝ) (k m : ℕ) (x : Hand F) :=
  rate σ 1 (rows x) (pairs x) + Sector.priceOut (Sector.format (data x)) +
  rate σ (k+1) (rows x) (pairs x) + rate σ m (rows x) (pairs x)

def branchFee (σ : ℝ) (k m : ℕ) (x : Hand F) :=
  expense x + (file x).1 + if 0 < rows x then branchWork σ k m x else 0

theorem branch_nonneg (x : Hand F) (k m : ℕ) :
    0 ≤ branchWork σ k m x := by
  have a := Sector.out_bound.nonneg (Sector.format (data x))
  unfold branchWork rate
  positivity

theorem ordinary_le (x : Hand F) (k m : ℕ) :
    expense x + (file x).1 ≤ branchFee σ k m x :=
  le_add_of_nonneg_right (by split;exact branch_nonneg _ _ _;exact le_rfl)

theorem expense_le (x : Hand F) (k m : ℕ) :
    expense x ≤ branchFee σ k m x :=
  (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (ordinary_le x _ _)

theorem yard_branch (x : Hand F) (k m : ℕ) :
    yard x ≤ branchFee σ k m x :=
  (yard_le x).trans (expense_le x k m)

theorem file_branch (x : Hand F) (k m : ℕ) :
    ((file x).1:ℝ) ≤ branchFee σ k m x :=
  (le_add_of_nonneg_left ((zero_le_one.trans (yard_ok x)).trans (yard_le x))).trans (ordinary_le x _ _)

theorem sizes {x : Hand F} (p : 0 < rows x) (k m : ℕ) :
    (rate σ 1 (rows x) (pairs x) + Sector.priceOut (Sector.format (data x)) ≤
       branchFee σ k m x) ∧
    rate σ (k+1) (rows x) (pairs x) ≤ branchFee σ k m x ∧
    rate σ m (rows x) (pairs x) ≤ branchFee σ k m x := by
  have a : branchWork σ k m x ≤ branchFee σ k m x := by
    rw [branchFee,ite_eq_left p]
    exact le_add_of_nonneg_left (add_nonneg ((zero_le_one.trans (yard_ok x)).trans (yard_le x))
      (Nat.cast_nonneg _))
  have u (d : ℕ) : 0 ≤ rate σ d (rows x) (pairs x) := by unfold rate;positivity
  have v := Sector.out_bound.nonneg (Sector.format (data x))
  unfold branchWork at a
  exact ⟨(le_add_of_nonneg_right (u _)).trans ((le_add_of_nonneg_right (u _)).trans a),
    (le_add_of_nonneg_left (add_nonneg (u _) v)).trans ((le_add_of_nonneg_right (u _)).trans a),
    (le_add_of_nonneg_left (add_nonneg (add_nonneg (u _) v) (u _))).trans a⟩

namespace Cell
variable (d : Cell F) (r : Passes F σ) (s : SignedTerminal.Solver r)
def fee := branchFee σ r.degree s.degree d.x
def lag := Digit.lag r.delay (rows d.x) (pairs d.x)

theorem initial : 1 ≤ d.fee r s := (yard_ok _).trans (yard_branch _ _ _)

end Cell
end NR15.Tier.Deal
