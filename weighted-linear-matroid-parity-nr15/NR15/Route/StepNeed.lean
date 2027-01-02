import NR15.Tier.NpDay
import NR15.Route.EarlyPace
import NR15.Route.Step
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

abbrev workInputs (ts : ι → Stage F) (us : ι → Port.Data F) (ss : ι → Row F) :=
  fun i => Engine.packet (ts i) (us i,(ss i).pack)

def WorkPaid (p : Tools F δ) (a : Design) : Prop :=
  ∀ (ι : Type u₀) (ts : ι → Stage F) (us : ι → Port.Data F)
      (ss : ι → Row F) (ms : ι → ℕ),
    (∀ i, Allowed p a (ts i) (ss i) (ms i)) →
      Paced F (workInputs ts us ss)
        (fun i => work p a (ts i) (us i) (ss i)) (time a δ ts ms) (depth ts)

theorem paced_pick_row {T : ι → ℝ} {Q : ι → ℕ} :
    Paced F (workInputs ts us ss) (inputs ts ss) T Q := by
  have h := Paced.input (F:=F) (a:=workInputs ts us ss) (T:=T) (Q:=Q)
  exact (h.fst.fst.pair h.fst.snd.snd).pair h.snd

theorem paced_soon
    (g : ∀ i, Score p a (ts i) (ss i) (ms i)) :
    Paced F (workInputs ts us ss)
      (fun i => decide (index a (ts i) (ss i) + a.D < a.d))
      (time a δ ts ms) (depth ts) := by
  have b := funded p a (ts:=ts) (ms:=ms) (fun i => (g i).base)
  have p₀ : Paced F (workInputs ts us ss) (inputs ts ss) (time a δ ts ms) (depth ts) :=
    paced_pick_row
  have j := paced_latest a (ts:=ts) (ss:=ss)
    (fun i => Route.toll_le p a (g i).base) p₀
  exact j.thenFixed ((Fixed.var.inc (.num a.D)).lt (.num a.d)) b

end NR15.Route
