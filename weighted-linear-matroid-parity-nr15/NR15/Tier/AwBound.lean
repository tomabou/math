import NR15.Tier.QhTour
import NR15.Tier.QgSource
import NR15.Tier.ArSpeed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Transmit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR53.Phys NR53.Phys.Reader NR53.Front
open Matrix Finset NR15.Log NR15.Ruler NR53.Phys.Uncut
open NR53.Branched NR53.Branched.Rescan.Renew NR53.Branched.Rescan.Renew.Raise
open NR53.Phys.Uncut.Timeline.Track NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Transit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*}
  {T : ι → ℝ} {δ : ℝ}
  {domain : Review.Data F → Prop} {fees : Review.Data F → ℕ → ℝ}
  {a : ι → Batch F} {solver : Sparse.Input F → Sparse.Stage F}
  {m : Mem Bool} {C N W j k R : ℕ} {s : Batch F}
  {z : Cabinet F} {x : Tableau F} {V : Grid F}
  {u₀ : ι → Grid F × Grid F} {v₀ : ι → Grid F}
  {k₀ w₀ n₀ j₀ c₀ r₀ : ι → ℕ} {m₀ : ι → Mem Bool}
  {z₀ : ι → Cabinet F} {x₀ : ι → Tableau F}


/-- Only sizes and permissions required by the physical lower pass.
The rows are already split at the descent boundary. -/
structure Pass (solver : Sparse.Input F → Sparse.Stage F) (s : Batch F)
    (m : Mem Bool) (z : Cabinet F) (x : Tableau F) (N C W j k : ℕ) : Prop where
  allowed : Allowed s
  read : Bar.PaidRead s.width s.rows j s.cap 0 z x
  sizes : Review.Sizes (W * (148*k)) (s.cap * (148*k)) (Review.archiveAll solver s.run)
  probes : Review.Shots (6*s.cap*s.width) (Review.woven (incoming s.width z x) solver s.run)
  permit : Hull.Permit s.width s.rows N C (56*k+8) (s.changes solver).2.1
    (s.changes solver).2.2.1 (s.changes solver).2.2.2 m

def duration (δ : ℝ) (fees : Review.Data F → ℕ → ℝ) (s : Batch F)
    (N C W j k R : ℕ) :=
  s.hot_charge fees + (Bar.charge j s.cap 0 : ℝ) +
    charge s.width s.rows s.cap W (148*k) + trialsCost s.width R s.cap +
    Hull.price δ N C (56*k+8)

structure Room (δ : ℝ) (fees : Review.Data F → ℕ → ℝ) (s : Batch F)
    (N C W j k R : ℕ) (t : ℝ) : Prop where
  hot : s.hot_charge fees ≤ t
  input : (Bar.charge j s.cap 0 : ℝ) ≤ t
  steps : charge s.width s.rows s.cap W (148*k) ≤ t
  legs : trialsCost s.width R s.cap ≤ t
  flags : Hull.price δ N C (56*k+8) ≤ t

theorem Pass.room (b : Pass solver s m z x N C W j k)
    (nn : ∀ D j, 0 ≤ fees D j) (h : 0 ≤ δ) (R : ℕ) :
    Room δ fees s N C W j k R (duration δ fees s N C W j k R) := by
  have p := (s.hot_min nn).1
  have q : 0 ≤ (Bar.charge j s.cap 0 : ℝ) := Nat.cast_nonneg _
  have a : 0 ≤ charge s.width s.rows s.cap W (148*k) := by unfold charge;positivity
  have c : 0 ≤ trialsCost s.width R s.cap := by unfold trialsCost charge;positivity
  have d := (b.permit.budget h).trans (b.permit.whole h)
  constructor <;> unfold duration <;> linarith only [p,q,a,c,d]

end NR15.Transmit
