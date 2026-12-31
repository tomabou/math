import NR53.RelayLiveRestart
import NR53.LaneCurrent
import NR53.UncutLongMove
import NR53.FlowEditRead
import NR53.FlowVelocityBuild
import NR53.FlowSpacePrice

/-! Translate the tree and rank charges into width and logarithmic factors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Cruise.Streaming.Account
open Finset Front Alarm OrderTree Front.Look Front.Look.ScanEnv
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {a : Track F}
  {n m s N U L b : ℕ} {δ : ℝ} {J : Issuer F} {p : Relay.Scan F} {c : ℕ}
  {g : Device F} {S : I → Track F} {P : I → ℕ}

/-! Elementary geometric bounds for an entire movement. The control count is separated from the number of positive time intervals. -/
section

structure Size (a : Track F) (U : ℕ) : Prop where
  fit : Padding a.top a.wide a.high a.cols a.window
  cols : a.cols ≤ U
  mass : initialMass a ≤ 10*U

namespace Size
variable (h : Size a U)
include h

end Size

end

/-! The part independent of the number of resets has the three-halves exponent. The parameter U bounds both columns and initial mass up to constants. -/
def depth (U : ℕ) : ℝ := (logFactor (12*U+1):ℝ)+1

/-! The rate keeps the number of full restarts explicit, for the actual run and for each adaptive query family. -/
def coeff := 13000000000052

/-! Dimension-only estimate and the smaller estimate for short histories. Both apply to the same code and running time. -/
section
open Held.Online Held.Online.Flex Held.Online.Sweep
variable {K C t : ℕ} {cell : ViewCode F}

/-! A dimension-only price, also used to account for preparing the input and reading the result of a trial. -/

theorem depth_bound (U : ℕ) : depth U ≤ 6*logFactor U := by
  have g : U+2 < 2^(logFactor U+1) := Nat.lt_pow_succ_log_self (by decide) _
  have w : 12*U+1+2 < 2^(4+(logFactor U+1)) := by
    rw [pow_add]
    exact (show 12*U+1+2 ≤ 2^4*(U+2) by omega).trans_lt
      (Nat.mul_lt_mul_of_pos_left g (by decide))
  have y : logFactor (12*U+1) < 4+(logFactor U+1) := Nat.log_lt_of_lt_pow (by omega) w
  have := logFactor_pos U
  unfold depth
  exact_mod_cast (show logFactor (12*U+1)+1 ≤ 6*logFactor U by omega)

end

end NR53.Phys.Uncut.Timeline.Track.Cruise.Streaming.Account
