import NR53.RivalReprise

/-! The initial cutoff covers the restart only when its measured distance reaches the threshold. Larger singleton counts automatically allow the full ordinary search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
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

variable {y : Loom F}

theorem measured_lt (p : 0 < y.r) (u : ℕ) : measured u y < y.r := by
  have a := firstTry_spec p u
  have b := a.gain
  have w : 2*(pairsAt y.baseInput (firstTry u y)).card ≤ y.r := a.valid.free.card_le
  by_cases e : (pairsAt y.baseInput (firstTry u y)).card = (pairsAt y.baseInput y.start).card
  · rw [measured,delta,a.strict e,distance_self];exact p
  unfold measured delta
  have := distance_card (pairsAt y.baseInput y.start) (pairsAt y.baseInput (firstTry u y))
  omega

theorem trial_crossed (p : 0 < y.r) (a : lengthLimit u y ≤ measured u y) :
    trialRadius u y = y.s*u := by
  have j := a.trans_lt (measured_lt p u)
  have b : lengthLimit u y = y.s*u := by unfold lengthLimit at *;omega
  apply le_antisymm ((trial_le u y).trans_eq b)
  exact b.ge.trans ((min_eq_left a).ge.trans (le_max_right _ _))

theorem square_covered (p : 0 < y.r) (e : band u y.s)
    (a : lengthLimit u y ≤ measured u y) :
    u^18 ≤ liftHigh u (trialRadius u y) := by
  have b : u^9 ≤ y.s := Nat.le_of_lt e
  rw [trial_crossed p a]
  exact (show u^18=u^9*u*u^8 by ring).trans_le
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)).trans (le_max_right _ _))

end NR53.Interval
