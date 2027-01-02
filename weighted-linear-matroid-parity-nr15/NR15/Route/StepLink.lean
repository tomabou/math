import NR15.Tier.NsDay
import NR15.Route.Sound
import NR15.Route.StepPace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Route

open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo NR15.Tune NR15.Terrain NR15.Ride
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Anchor NR15.Payments
open NR15.Tenure NR15.Ages NR15.Spine
open scoped Classical symmDiff
universe u₀
variable {F : Type} [Field F] [DecidableEq F] {ι : Type u₀} {δ : ℝ}
  {t : Stage F} {n d q k j i l m w e : ℕ} {a : Design} {p : Tools F δ}
  {V W : t.Snapshot} {X Y Z K J : Selection t.pairs} {S₀ : Selection t.rows}
  {b : Port.Book F} {h : Pitch} {c : Mem ℕ} {y : Bunch F} {u : Port.Data F}
local notation "R" => radius t
local notation "P" => a.P (radius t)
local notation "H" => a.H (radius t)
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000

open NR15.Stairs.Gangway
variable {ts : ι → Stage F} {us : ι → Port.Data F} {vs : ∀ i, (ts i).Snapshot}
variable {ss : ι → Row F} {ms : ι → ℕ}
set_option maxHeartbeats 1800000

theorem WorkPaid.stepPaid (pw : WorkPaid.{u₀} p a) (ok : a.Ready δ) :
    StepPaid.{u₀} p a := by
  intro ι ts us ss ms g
  exact paced_step (ts:=ts) (us:=us) (ss:=ss) (ms:=ms) ok pw g

theorem linked_won (p : Tools F δ) (ok : a.Ready δ) (high : 2 ≤ a.c) :
    StepWon p a := by
  intro t s S₀ K g u
  exact step_sound p ok high g u

end NR15.Route
