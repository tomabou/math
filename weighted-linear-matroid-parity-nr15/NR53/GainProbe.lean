import NR53.CompleteRun
import NR53.RivalHigh
import NR53.RivalMid
import NR53.SquareSolver

/-! Try the original batched search to an intermediate distance. A square-root restart is allowed only after a measured crossing. -/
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

def band (u t : ℕ) := u^9 < t

instance (u t : ℕ) : Decidable (band u t) := by unfold band;infer_instance

def lengthLimit (u : ℕ) (y : Loom F) := min y.r (y.s * u)

def firstTry (u : ℕ) (y : Loom F) := y.upper (lengthLimit u y)

def measured (u : ℕ) (y : Loom F) := delta y.baseInput y.start (firstTry u y)

def squareTry (y : Loom F) := SquareRoot.run y.baseInput y.start y.r

def retryAt (u : ℕ) (y : Loom F) :=
  if lengthLimit u y ≤ measured u y then squareTry y else firstTry u y

def hybrid (u : ℕ) (y : Loom F) :=
  if band u y.s then retryAt u y else y.rapid

def finalTry (x : Request F) :=
  if x.2.1^8 < x.1.s then hybrid x.2.1 x.1 else x.1.middle x.1.r

def trialReach (u : ℕ) (y : Loom F) :=
  reachBill (fast F) y.baseInput y.start (lengthLimit u y)

def trialRadius (u : ℕ) (y : Loom F) :=
  max (trialReach u y) (min (lengthLimit u y) (measured u y))

theorem trial_le (u : ℕ) (y : Loom F) : trialRadius u y ≤ lengthLimit u y :=
  max_le (reach_le _ _ _ _) (min_le_left _ _)

theorem firstTry_spec (p : 0 < y.r) (u : ℕ) : y.From (lengthLimit u y) (firstTry u y) :=
  upper_spec p _

theorem square_spec (p : 0 < y.r) : y.From y.r (squareTry y) :=
  SquareRoot.correct (x:=y.baseInput) (v:=y.start) (valid y.tray y.sized) p y.r

theorem retryAt_spec (p : 0 < y.r) (u : ℕ) : y.From y.r (retryAt u y) := by
  rw [retryAt]
  split
  · exact square_spec p
  next h =>
    have a := firstTry_spec p u
    exact ⟨a.valid,a.units,Or.inl (a.goal.resolve_right h),a.gain,a.strict⟩

theorem hybrid_spec (p : 0 < y.r) (u : ℕ) : y.From y.r (hybrid u y) := by
  rw [hybrid]
  split
  · exact retryAt_spec p _
  · exact upper_spec p _

theorem final_spec (p : 0 < x.1.r) : x.1.From x.1.r (finalTry x) := by
  unfold finalTry
  split
  · exact hybrid_spec p _
  · exact middle_spec p _

end NR53.Interval
