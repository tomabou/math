import NR15.Cost.Call
import NR15.Cost.Prefix

/-!
The common upper bound for local recursive calls, observed columns and
per-visit work. The logarithm in this file depends only on the number
of rows. Extra factors for reading the input and the different scales
of each subproblem are kept out of these sums.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Cost
open NR53 Real Finset

variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p} {c : Fin p → ℤ}
  {X Y : Snapshot r p e} {b : Counts} {l : List ℕ} {μ : ℝ}

def rates (d : ℕ) (μ : ℝ) (r : ℕ) (l : List ℕ) := (l.map (rootRate d μ r)).sum

theorem rates_eq (d : ℕ) (μ : ℝ) (r : ℕ) (l : List ℕ) :
    rates d μ r l = (r:ℝ) ^ (beta (d+1) - 1/2 + μ) * roots l := by
  induction l with
  | nil => simp [rates]
  | cons a l ih =>
    rw [roots_cons, mul_add, ← ih]
    exact List.sum_cons

def marked (μ : ℝ) (r : ℕ) (b : Counts) :=
  (r:ℝ)^(1/2+μ) * ((b.added:ℝ)+b.removed)

def oneScale (d : ℕ) (μ : ℝ) (r : ℕ) :=
  (r:ℝ)^(beta d+μ) * logFactor r

theorem High.total (v : High A c X Y b l) (hr : 0 < r) {K : Selection p}
    (full : Completed A K ∅) (gap : 4*cost c K ≤ X.amount c + 12*r)
    (clean : X.marks = ∅) (small : X.vertices ≤ 2*r) (d : ℕ) (μ : ℝ) :
    rates d μ r l + marked μ r b ≤ 135116 * oneScale (d+1) μ r := by
  obtain ⟨a,j,_⟩ := v.bounds hr full gap clean small
  have u : (0:ℝ) < r := by exact_mod_cast hr
  have hm : (b.added:ℝ)+b.removed ≤ 15000*r*logFactor r := by
    exact_mod_cast (show b.added + b.removed ≤ 15000*r*logFactor r by omega)
  have visit : rates d μ r l ≤ 120116 * oneScale (d+1) μ r := by
    rw [rates_eq]
    refine (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq ?_
    have q : (r:ℝ)^(beta (d+1)-1/2+μ) * √(r:ℝ) = (r:ℝ)^(beta (d+1)+μ) := by
      rw [sqrt_eq_rpow,← rpow_add u]
      congr 1
      ring
    unfold oneScale
    rw [← q]
    ring
  have mark : marked μ r b ≤ 15000 * oneScale (d+1) μ r := by
    unfold marked oneScale
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    have q : (r:ℝ)^(1/2+μ) * r ≤ (r:ℝ)^(beta (d+1)+μ) := by
      rw [← rpow_add_one (ne_of_gt u)]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hr)
        (by linarith [beta_gt (d+1)])
    calc
      _ = 15000 * ((r:ℝ)^(1/2+μ) * r * logFactor r) := by ring
      _ ≤ _ := by gcongr
  linarith only [visit,mark]

/-- Every collection of children of a single call is charged by width.
In particular the sizes of individual stars need not be comparable. -/
theorem children {ι : Type*} {s : Finset ι} (d : ℕ) (hr : 0 < r) (hm : 0 ≤ μ)
    {g n M : ℕ} {height width : ι → ℕ}
    (shape : ∀ i ∈ s, height i ≤ M * selectGate d r g)
    (total : ∑ i ∈ s, width i ≤ n) :
    ∑ i ∈ s, (width i:ℝ) * (height i:ℝ)^(beta d+μ) ≤
      n * (M:ℝ)^(beta d+μ) * rootRate d μ r g := by
  have hx : 0 ≤ beta d + μ := by linarith [beta_gt d]
  have cost := rate_child d hr hm (g := g) (Nat.cast_nonneg _) le_rfl
  calc
    _ ≤ ∑ i ∈ s, (width i:ℝ) * ((M:ℝ)^(beta d+μ) * rootRate d μ r g) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
      have u : (height i:ℝ) ≤ M*(selectGate d r g:ℝ) := by exact_mod_cast shape i hi
      refine (rpow_le_rpow (by positivity) u hx).trans ?_
      rw [mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left cost (by positivity)
    _ ≤ _ := by
      rw [← sum_mul, ← Nat.cast_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr total) (by positivity)) (rootRate_nonneg ..)

end NR15.Cost
