import NR15.Tune.Iterate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tune

open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {δ : ℝ}
  {i j k h m a q n R d D w P s y g u v r b : ℕ} {t : Stage F}

/-- We only use roots to form small integer ratios. This lemma is
purely about the final real-valued majorant. -/
theorem fraction (z : 1 ≤ m) (a : 1 ≤ q)
    (v : g^m ≤ q*R) (w : 1 ≤ R) (e : (b:ℝ) ≤ δ*m) :
    (g:ℝ)^b ≤ ((q^b:ℕ):ℝ)*(R:ℝ)^δ := by
  have x : (g:ℝ)^m ≤ (q:ℝ)*R := by exact_mod_cast v
  have y : ((q:ℝ)^b) ≤ ((q:ℝ)^b)^m :=
    le_self_pow₀ (one_le_pow₀ (by exact_mod_cast a)) (by omega)
  have t : (R:ℝ)^b ≤ ((R:ℝ)^δ)^m := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast w) e
  apply le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity)
  rw [← pow_mul,Nat.mul_comm,pow_mul,mul_pow,Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) x _).trans ((mul_pow ..).le.trans
    (mul_le_mul y t (by positivity) (by positivity)))


end NR15.Tune
