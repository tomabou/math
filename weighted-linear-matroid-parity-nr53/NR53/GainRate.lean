import NR53.SlotBills
import NR53.GainThreshold

/-! Both scalar estimates cover the very same deterministic run. No oracle chooses the cheaper estimate. -/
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

def rapidUnits (u : ℕ) (y : Loom F) :=
  min (liftHigh u (fullReach y))
    (slot u (allot u y.s 8) (y.profit y.rapid))

def trialUnits (u : ℕ) (y : Loom F) := liftHigh u (trialRadius u y)

def reducedHigh (u : ℕ) (y : Loom F) :=
  if band u y.s then trialUnits u y else rapidUnits u y

def reducedMid (u : ℕ) (y : Loom F) :=
  min (localMid u y) (slot u (allot u y.s 6) (y.profit (y.middle y.r)))

def reduced (x : Request F) :=
  if x.2.1^8 < x.1.s then reducedHigh x.2.1 x.1 else reducedMid x.2.1 x.1

def observedRate (x : Request F) :=
  if x.2.1^8 < x.1.s then liftHigh x.2.1 (inspected x.2.1 x.1) else localMid x.2.1 x.1

theorem reduced_le (x : Request F) : reduced x ≤ observedRate x := by
  unfold reduced observedRate
  split
  · rw [reducedHigh,inspected];split
    · exact le_rfl
    exact min_le_left _ _
  exact min_le_left _ _

theorem observed_le (p : 0 < x.1.r) (a : x.1.r ≤ x.2.1^12) : observedRate x ≤ second x := by
  have t : 0 < x.2.1 := Nat.pos_of_ne_zero fun z => by
    have r := p.trans_le a
    simp [z] at r
  rw [observedRate]
  split
  next g =>
    rw [second,ite_eq_left g]
    exact max_le (Nat.pow_le_pow_right t (by decide : 16 ≤ 20))
      ((Nat.mul_le_mul_right _ ((inspected_le _ _).trans a)).trans_eq (by unfold whole;ring))
  next g =>
    have j := rated_le p a
    rw [rated,ite_eq_right g] at j
    exact j

theorem trial_floor (p : 0 < u) (y : Loom F) : u^12 ≤ trialUnits u y :=
  (Nat.pow_le_pow_right p (by decide : 12 ≤ 16)).trans (le_max_left _ _)

theorem rapid_floor (p : 0 < u) (y : Loom F) : u^12 ≤ rapidUnits u y :=
  le_min ((Nat.pow_le_pow_right p (by decide : 12 ≤ 16)).trans (le_max_left _ _))
    (slot_low p (by decide : 3 ≤ 8) (by decide) _ _)

theorem high_floor (p : 0 < u) (y : Loom F) : u^12 ≤ reducedHigh u y := by
  rw [reducedHigh];split
  · exact trial_floor p _
  · exact rapid_floor p _

theorem mid_floor (p : 0 < u) (y : Loom F) : u^12 ≤ reducedMid u y := by
  have r := Nat.pow_le_pow_right p (by decide : 12 ≤ 14)
  exact le_min (r.trans ((le_max_left _ _).trans (le_max_left _ _)))
    (slot_low p (by decide : 3 ≤ 6) (by decide) _ _)

theorem both_bounds {m n : ℕ} {B c r : ℝ}
    (a : B ≤ c*((m:ℝ)*r)) (b : B ≤ c*((n:ℝ)*r)) :
    B ≤ c*((min m n:ℕ)*r) := by
  rcases le_total m n with p|p
  · rw [min_eq_left p];exact a
  rw [min_eq_right p];exact b

end NR53.Interval
