import NR53.TieLabDigitPrice

/-! A uniform scale change absorbs the private and padded dimensions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

variable {r n j : ℕ}

def magnify (δ : ℝ) (k j : ℕ) := (k:ℝ)^((5:ℝ)/3+δ)*k*((k:ℝ)+1)^j

theorem phase_inflate (p : 0 < δ) (w : 0 < r) (x : Active F)
    (a : r ≤ k*x.val.rows) (b : n ≤ k*Phase.width x) :
    Route.phaseTime δ r n * (logFactor n:ℝ)^j ≤
      magnify δ k (j+2) * allowance δ (j+2) x := by
  have h : (logFactor n:ℝ) ≤ ((k:ℝ)+1)*logFactor (Phase.size x) := by
    exact_mod_cast logFactor_scale (b.trans (Nat.mul_le_mul_left k (Nat.le_add_right _ _)))
  have ar : (r:ℝ) ≤ (k:ℝ)*x.val.rows := by exact_mod_cast a
  have bn : (n:ℝ) ≤ (k:ℝ)*Phase.width x := by exact_mod_cast b
  calc
    _ = (r:ℝ)^(5/3+δ)*n*(logFactor n:ℝ)^(j+2) := by
      unfold Route.phaseTime Route.multiplier
      rw [Real.rpow_add (by positivity),pow_add]
      ring
    _ ≤ ((k:ℝ)*x.val.rows)^(5/3+δ) * (k*Phase.width x) *
        (((k:ℝ)+1)*logFactor (Phase.size x))^(j+2) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      unfold magnify allowance
      rw [mul_pow]
      ring

end NR53.Branched.Rescan.Outer
