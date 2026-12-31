import NR53.TierCommon
import NR53.RatioNatural

/-! Computable integer scales. Pad the common cap by a constant so that all thresholds are exact powers of the same integer. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}
def scale (m : ℕ) := roof (roof (cubefloor m + 1))
theorem scale_pos (m : ℕ) : 0 < scale m := roof_pos _

theorem cap (m : ℕ) : m ≤ scale m ^ 12 := by
  have q (n : ℕ) : n ≤ roof n ^ 2 := by rw [pow_two];exact roof_sq _
  have a : cubefloor m + 1 ≤ scale m ^ 4 :=
    (q _).trans (by rw [show (4:ℕ)=2*2 by decide,pow_mul];exact Nat.pow_le_pow_left (q _) _)
  rw [show (12:ℕ)=4*3 by decide,pow_mul]
  exact (cubic_lt m).le.trans (Nat.pow_le_pow_left a _)

theorem size (p : 0 < m) : scale m ^ 12 ≤ 4096*m := by
  have q (n : ℕ) (b : 0 < n) : (roof n-1)^2 ≤ n-1 :=
    Nat.le_sub_one_of_lt (roof_thin b)
  have a : (scale m - 1)^4 ≤ cubefloor m := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact (Nat.pow_le_pow_left (q _ (roof_pos _)) _).trans (q (cubefloor m+1) (by omega))
  have l : 2 ≤ scale m := by
    have c := cubic_pos p
    have t := roof_sq (cubefloor m+1)
    have g := roof_sq (roof (cubefloor m+1))
    have : 1 < roof (cubefloor m+1) := by
      by_contra! s
      have b := Nat.mul_le_mul s s
      omega
    by_contra! s
    unfold scale at s
    have b := Nat.mul_le_mul (Nat.le_of_lt_succ s) (Nat.le_of_lt_succ s)
    omega
  calc
    _ ≤ (2*(scale m-1))^12 := Nat.pow_le_pow_left (by omega) _
    _ = 4096*((scale m-1)^4)^3 := by rw [mul_pow,← pow_mul];rfl
    _ ≤ 4096*m := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left a _).trans (cubic_le m))

theorem paid_scale [DecidableEq F] (m : I → ℕ) :
    Paid F m (fun i => scale (m i)) (fun i => (m i:ℝ)+1) := by
  let T := fun i => (m i:ℝ)+1
  have b : Budget T := by intro i;unfold T;simp
  have h := paid_cubefloor F m b (fun _ => le_add_of_nonneg_right zero_le_one)
  let y := fun i => cubefloor (m i)+1
  have z : Paid F m y T := h.thenFixed (Fixed.var.inc (Fixed.num 1)) b
  have l (i) : (y i:ℝ) ≤ T i := by
    unfold y T
    exact_mod_cast Nat.add_le_add_right ((cube_self _).trans (cubic_le _)) 1
  exact (z.seq (paid_roof F y b (fun _ => Nat.succ_pos _) l)).seq
    (paid_roof F (fun i => roof (y i)) b (fun _ => roof_pos _)
      (fun i => (Nat.cast_le.mpr (roof_le (Nat.succ_pos _))).trans (l i)))

end NR53.Interval
