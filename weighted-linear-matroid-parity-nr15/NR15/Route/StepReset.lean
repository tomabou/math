import NR15.Route.StepNeed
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

theorem paced_reset_inputs (ok : a.Ready δ)
    (g : ∀ i, Score p a (ts i) (ss i) (ms i))
    (late : ∀ i, a.d ≤ index a (ts i) (ss i)+a.D) :
    Paced F (workInputs ts us ss)
      (workInputs ts (fun i => port p a (ts i) (ss i)) (fun i => reset p a (ts i) (ss i)))
      (time a δ ts ms) (depth ts) := by
  have q (i) := (g i).close (late i)
  have b (i) : fullPay a δ (ts i) ≤ time a δ ts ms i := a.allot_mono p.pos (q i).1
  have l (i) := (q i).2.1
  have y := (paced_port (ts:=ts) (ss:=ss) ok l).mono b
  have r := (paced_early (ts:=ts) (ss:=ss) ok l (fun i => (q i).2.2.1)).mono b
  have rows := r.congr (d:=fun i => (reset p a (ts i) (ss i)).pack)
    (fun i => (q i).2.2.2.1.symm)
  exact (paced_pick_row (ts:=ts) (us:=us) (ss:=ss)).seq
    ((y.fst.fst.pair (y.fst.snd.pair rows)).pair y.snd)

theorem paced_late (ok : a.Ready δ) (pw : WorkPaid.{u₀} p a)
    (g : ∀ i, Score p a (ts i) (ss i) (ms i))
    (late : ∀ i, a.d ≤ index a (ts i) (ss i)+a.D) :
    Paced F (workInputs ts us ss)
      (fun i => work p a (ts i) (port p a (ts i) (ss i)) (reset p a (ts i) (ss i)))
      (time a δ ts ms) (depth ts) :=
  (paced_reset_inputs (us:=us) ok g late).seq
    (pw ι ts (fun i => port p a (ts i) (ss i)) (fun i => reset p a (ts i) (ss i)) ms
      (fun i => ((g i).close (late i)).2.2.2.2))

end NR15.Route
