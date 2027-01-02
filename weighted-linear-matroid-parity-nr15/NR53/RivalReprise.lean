import NR53.GainProbe

/-! The local scale is read from the request. The radius is only a
parameter in the proof of the running time, never in a branch condition. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}
open Ordinary Rack Loom
variable [DecidableEq F]
variable {x : Request F}
open Ordinary.Route

def fullReach (y : Loom F) := reachBill (fast F) y.baseInput y.start y.r
def simpleReach (y : Loom F) := reachBill (unitService (HI.first F)) y.baseInput y.start y.r

def inspected (u : ℕ) (y : Loom F) :=
  if band u y.s then trialRadius u y else fullReach y

theorem inspected_le (u : ℕ) (y : Loom F) : inspected u y ≤ y.r := by
  rw [inspected];split
  · exact (trial_le _ _).trans (min_le_left _ _)
  exact reach_le _ _ _ _

def localMid (u : ℕ) (y : Loom F) :=
  liftMid u (simpleReach y) (y.profit (y.middle y.r))

def rated (x : Request F) :=
  if x.2.1^8 < x.1.s then liftHigh x.2.1 (fullReach x.1) else localMid x.2.1 x.1

theorem rated_le (p : 0 < x.1.r) (a : x.1.r ≤ x.2.1^12) : rated x ≤ second x := by
  have t : 0 < x.2.1 := Nat.pos_of_ne_zero fun z => by
    have r := p.trans_le a
    simp [z] at r
  unfold rated second
  split
  · refine max_le (Nat.pow_le_pow_right t (by decide : 16 ≤ 20)) ?_
    exact (Nat.mul_le_mul_right _ ((reach_le _ _ _ _).trans a)).trans_eq (by unfold whole;ring)
  · refine max_le (le_trans (max_le ?_ ?_) (le_max_left _ _)) (le_max_right _ _)
    · exact Nat.pow_le_pow_right t (by decide)
    exact (Nat.mul_le_mul_right _ ((reach_le _ _ _ _).trans a)).trans_eq (by ring)

end NR53.Interval
