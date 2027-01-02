import NR15.Flag.Supply

/-! The full-horizon service is used only after freshening and only in
an exceptional region. It costs one h-sized allocation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Phys NR53.Phys.Uncut
open Consent Finset Renew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {h n b k : ℕ} {d : 0 < δ}

theorem high_power (d : 0 < δ) {m h : ℕ} (p : 0 < h) (l : m ≤ 100*(h*h)) :
    (m:ℝ)^((3:ℝ)/2+δ) ≤ ((100*(h*h):ℕ):ℝ)^δ * ((1000*(h*h)*h:ℕ):ℝ) := by
  have a : 0 < ((100*(h*h):ℕ):ℝ) := by positivity
  refine (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr l) (by positivity)).trans_eq ?_
  rw [add_comm,Real.rpow_add a]
  congr 1
  have y : ((100*(h*h):ℕ):ℝ) = (10*(h:ℝ))^(2:ℝ) := by
    norm_num;ring
  rw [y,← Real.rpow_mul (by positivity)]
  norm_num;ring

theorem Waiting.large_price (q : Waiting d t s n) (z : Shape t h n b) (u : h ≤ k) :
    cost t (freshen t s) + ((200*n:ℕ):ℝ)*(high t s:ℝ)^((3:ℝ)/2+δ)*
      (logFactor (200*n):ℝ)^6 ≤ rate δ h n k := by
  have p := z.pos
  have a : 1 ≤ ((100*(h*h):ℕ):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (show 0 < 100*(h*h) by positivity)) d.le
  let x := ((100*(h*h):ℕ):ℝ)^δ
  let f i := x*((i*(h*h)*n*h*logFactor (200*n)^6:ℕ):ℝ)
  have e : cost t (freshen t s) ≤ f 40 := by
    refine (q.prepared.work z.rank z.span).trans ?_
    exact le_mul_of_one_le_left (by positivity) a |>.trans' (Nat.cast_le.mpr
      ((Nat.le_mul_of_pos_right _ p).trans (Nat.le_mul_of_pos_right _
        (pow_pos (logFactor_pos _) _))))
  refine (add_le_add e (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (high_power d p (q.high_le z)) (by positivity))
      (by positivity))).trans ?_
  refine le_trans ?_ (rate_mono u)
  change f 40 + _ ≤ f (10^12)
  have w : ((200*n:ℕ):ℝ) * (x*((1000*(h*h)*h:ℕ):ℝ)) * (logFactor (200*n):ℝ)^6 =
      f 200000 := by
    unfold f;push_cast;ring
  change f 40 + ((200*n:ℕ):ℝ) * (x*((1000*(h*h)*h:ℕ):ℝ)) *
    (logFactor (200*n):ℝ)^6 ≤ _
  rw [w]
  unfold f
  rw [← mul_add,← Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans a)
  apply Nat.cast_le.mpr
  rw [← add_mul,← add_mul,← add_mul,← add_mul]
  gcongr;omega

end NR15.Flag.Station

