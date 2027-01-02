import NR53.AdaptSize
import NR53.RecoveryBound

/-! Convert the recovery cost into exactly the power used for a lower-band increment. A full-width recovery can then be charged above the seven-twelfths threshold as well. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {u v m n N k : ℕ}
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
open Ordinary Rack Loom
variable [DecidableEq F]
variable {x : Request F}

theorem target_le (e : 0 < δ) (p : 0 < u) (q : m ≤ u^12)
    (b : n ≤ N) (z : u^12 ≤ N) :
    Recovery.target δ m n ≤ (u^15:ℕ)*rate δ u N := by
  have j := logFactor_mono (q.trans z)
  have l := logFactor_mono b
  rw [← price_eq (g:=5/4) u (i:=15) (by norm_num)]
  refine (Recovery.target_plain ..).trans ?_
  unfold rate Route.multiplier
  rw [show (↑(u^12):ℝ)^((5:ℝ)/4)*( (↑(u^12):ℝ)^δ * N * (logFactor N:ℝ)^2) =
    (↑(u^12):ℝ)^(5/4+δ)*N*logFactor N*logFactor N by
      rw [Real.rpow_add (by positivity)];ring]
  gcongr

end NR53.Interval
