import NR15.Route.StepReset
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

theorem paced_step (ok : a.Ready δ) (pw : WorkPaid.{u₀} p a)
    (g : ∀ i, Score p a (ts i) (ss i) (ms i)) :
    Paced F (fun i => Engine.packet (ts i) (us i,(ss i).pack))
      (fun i => step p a (ts i) (us i) (ss i)) (time a δ ts ms) (depth ts) := by
  let early := fun i => decide (index a (ts i) (ss i) + a.D < a.d)
  have b := funded p a (ts:=ts) (ms:=ms) (fun i => (g i).base)
  have test := paced_soon (us:=us) g
  have y := pw {i // early i = true} (fun i => ts i.val) (fun i => us i.val)
    (fun i => ss i.val) (fun i => ms i.val)
    (fun i => (g i.val).stay (of_decide_eq_true i.property))
  have n := paced_late (ι:={i // early i = false}) (ts:=fun i => ts i.val)
    (us:=fun i => us i.val) (ss:=fun i => ss i.val) (ms:=fun i => ms i.val)
    ok pw (fun i => g i.val) (fun i => le_of_not_gt (of_decide_eq_false i.property))
  have c := Paced.choose (t:=early)
    (b:=fun i => work p a (ts i) (us i) (ss i))
    (d:=fun i => work p a (ts i) (port p a (ts i) (ss i)) (reset p a (ts i) (ss i)))
    b test y n
  exact c.congr (fun _ => by simp only [early,step,decide_eq_true_eq])

end NR15.Route
