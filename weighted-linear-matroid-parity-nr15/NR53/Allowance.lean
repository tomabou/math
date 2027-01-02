import NR53.PositiveInput
import NR53.SetupCode

/-! The single-digit budget and its contribution to the user's bound. -/
set_option autoImplicit false
namespace NR53
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ} {d : ℕ}

namespace Phase

def width (x : Active F) := 2*x.val.pairs
def size (x : Active F) := width x + x.val.rows
def count (x : Active F) := digits (height x.val) (high x.val)

noncomputable def allowance (ε : ℝ) (d : ℕ) (x : Active F) :=
  (x.val.rows:ℝ)^((5:ℝ)/3+ε)*width x * (logFactor (size x):ℝ)^d

noncomputable def total (ε : ℝ) (d : ℕ) (x : Active F) :=
  (count x : ℝ)*allowance ε d x

section
omit [Field F] [DecidableEq F]

theorem width_pos (x : Active F) : 0 < width x := Nat.mul_pos (by decide) x.property.2

theorem height_pos (x : Active F) : 0 < height x.val := lt_min x.property.1 (width_pos x)

theorem count_pos (x : Active F) : 0 < count x := by unfold count digits; omega

theorem bound_count (x : Active F) (W : ℕ) (h : x.val.bounded W) :
    count x ≤ 5*logFactor (size x)*logFactor W := by
  have a := digits_bound (height x.val) x.val.pairs (high x.val)
  have b : 2*x.val.pairs + height x.val ≤ size x :=
    Nat.add_le_add_left (min_le_left _ _) _
  exact a.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (logFactor_mono b))
    (logFactor_mono (high_le.mpr h)))

theorem covers (x : Active F) (d : ℕ) :
    wideTime ((9:ℝ)/4+ε) x.val.rows (width x) ≤ allowance ε d x := by
  have hr : (1:ℝ) ≤ x.val.rows := by exact_mod_cast x.property.1
  have hlog : (1:ℝ) ≤ logFactor (size x) := by exact_mod_cast logFactor_pos (size x)
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr
    (by linarith : (9:ℝ)/4+ε-1 ≤ 5/3+ε)) (Nat.cast_nonneg (width x))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog))

theorem covers_width (x : Active F) (d : ℕ) (hε : 0 < ε) :
    (width x : ℝ) ≤ allowance ε d x := by
  have a := wide_cover (t := width x) x.property.1 (by linarith : 2 ≤ (9:ℝ)/4+ε)
  have hr : (1:ℝ) ≤ x.val.rows := by exact_mod_cast x.property.1
  exact (le_mul_of_one_le_left (by positivity) hr).trans (a.trans (covers x d))

theorem budget (F : Type) (hε : 0 < ε) (d : ℕ) : Budget (allowance (F := F) ε d) :=
  (Budget.of_nat width_pos).grow (fun i => covers_width i d hε)

theorem total_budget (F : Type) (hε : 0 < ε) (d : ℕ) : Budget (total (F := F) ε d) :=
  (Budget.of_nat count_pos).mul (budget F hε d)

theorem part (x : Active F) (hε : 0 < ε) (d : ℕ) :
    allowance ε d x ≤ total ε d x :=
  le_mul_of_one_le_left ((budget F hε d).nonneg x) ((Budget.of_nat count_pos) x)

theorem fits (x : Active F) {W C t : ℕ} (h : x.val.bounded W)
    (time : (t:ℝ) ≤ C*total ε d x) :
    Within ε (5*C+1) (d+1) x.val.rows x.val.pairs W t := by
  have good : ¬ (x.val.rows = 0 ∨ x.val.pairs = 0) :=
    not_or.mpr ⟨x.property.1.ne',x.property.2.ne'⟩
  rw [Within,ite_eq_right good]
  have a : (count x:ℝ) ≤ 5*(logFactor (size x):ℝ)*logFactor W := by
    exact_mod_cast bound_count x W h
  apply time.trans
  unfold total
  calc
    _ ≤ C * (5*(logFactor (size x):ℝ)*logFactor W * allowance ε d x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (by unfold allowance; positivity))
        (Nat.cast_nonneg _)
    _ ≤ ((5*C+1:ℕ):ℝ) * ((logFactor (size x):ℝ)*logFactor W * allowance ε d x) := by
      rw [show (C:ℝ) * (5*logFactor (size x)*logFactor W * allowance ε d x) =
        ((5*C:ℕ):ℝ)*((logFactor (size x):ℝ)*logFactor W*allowance ε d x) by push_cast; ring]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _))
        (by unfold allowance; positivity)
    _ = _ := by
      unfold allowance size width
      rw [pow_succ]
      push_cast
      ring

end

theorem input_paid (hε : 0 < ε) (d : ℕ) :
    Paid F Subtype.val (fun i : Active F => setup i.val) (allowance ε d) :=
  (paid_setup (square_product F ε hε) (by linarith)
    (fun i : Active F => i.val) (fun i => i.property.1) (fun i => i.property.2)).mono
      (fun i => covers i d)

end Phase
end NR53
