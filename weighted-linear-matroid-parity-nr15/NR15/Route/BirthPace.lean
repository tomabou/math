import NR15.Tier.NnDay
import NR15.Route.Birth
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
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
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

theorem paced_birth (ok : a.Ready δ) (v : ∀ i, CanStart a (ts i) (us i)) :
    Paced F (fun i => Engine.packet (ts i) (us i))
      (fun i => birth a (ts i) (us i))
      (fun i => fullPay a δ (ts i)) (depth ts) := by
  let X := fun i => Engine.packet (ts i) (us i)
  let T := fun i => fullPay a δ (ts i)
  let Q := depth ts
  let ws := fun i => (Port.view (ts i) (us i).2).live.card
  have small : δ ≤ 1 := ok.small.trans (by norm_num)
  have b : Budget T := fun i => pay_one _ _ ok.pos small
  have h := Paced.input (F:=F) (a:=X) (T:=T) (Q:=Q)
  have u := h.fst.snd
  have w : Paced F X ws T Q := paced_mask_size (ns:=fun i => (ts i).rows)
    (f:=fun i => (us i).2.1.2) h.fst.fst.fst.fst.fst u.snd.fst.snd b
    (fun i => (Nat.cast_le.mpr (Terrain.ambient a (ts i))).trans (payN _ _ ok.pos small))
  have n := u.fst.snd.snd.fst.fst.fst.fst.fst
  have z := ((h.fst.fst.pair (w.pair u)).pair h.snd).seq
    (Gangway.paced_enter (a:=a) (ws:=ws) (ts:=ts) (us:=us) Q ok.pos small v)
  have zero := ((Fixed.num (F:=F) 0).paid X b).paced Q
  have init := ((Stack.fixed_empty (F:=F)).paid X b).paced Q
  exact w.pair (n.pair (z.fst.pair (zero.pair (init.pair (z.snd.pair u.snd)))))

theorem paced_born (ok : a.Ready δ) (v : ∀ i, Startable a (ts i) (vs i) (us i))
    (h : ∀ i, (new (ts i) (vs i)).wide) :
    Paced F (fun i => Engine.packet (ts i) (us i))
      (fun i => birth a (ts i) (us i))
      (fun i => fullPay a δ (ts i)) (depth ts) :=
  paced_birth ok (fun i => (v i).enabled (h i))

end NR15.Route
