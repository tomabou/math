import NR15.Flag.RouteHit
import NR15.Route.Bridge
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
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {s r : Row F}
local notation "λ₀" => pitch a t s.w s.d
local notation "V₀" => shadow t s.b K
local notation "X₀" => (Port.view t s.b).chosen
local notation "S₁" => (Port.view t s.b).live
local notation "z₀" => history t s K
local notation "J₀" => index a t s
local notation "B₀" => bid a t s.w

open NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Stairs.Gangway
variable {ts : ι → Stage F} {ss rs : ι → Row F} {ms js : ι → ℕ} {bs : ι → Port.Book F}
  {os : ι → Direct.Storage F} {cs : ι → Mem ℕ} {ys : ι → Bunch F}
  {A₀ A₁ : Type} {x : ι → A₀} {v : ι → A₁} {T : ι → ℝ} {Q : ι → ℕ}



theorem paced_repeatAt (ok : a.Ready δ)
    (g : ∀ i, Tested p a (ts i) (ss i) (ms i)) :
    Paced F (inputs ts ss) (fun i => (repeatAt p a (ts i) (ss i)).pack)
      (time a δ ts ms) (depth ts) := by
  have h := Paced.input (F:=F) (a:=inputs ts ss) (T:=time a δ ts ms) (Q:=depth ts)
  have u := h.fst.snd.snd.snd.snd.snd
  have q := paced_quick ok g
  have r := paced_later (fun i => toll_le p a (g i).base) h u.fst u.snd.fst u.snd.snd
  have v := (paced_hit ok g).fst
  have z := Paced.choose (b:=fun i => (quick p a (ts i) (ss i)).pack)
    (d:=fun i => ((ss i).later (ss i).c (ss i).y (ss i).b).pack)
    (funded p a (fun i => (g i).base)) v (q.pull Subtype.val) (r.pull Subtype.val)
  exact z.congr (fun i => (apply_ite (Row.pack (F:=F)) _ _ _).symm)

theorem paced_retry_of (ok : a.Ready δ)
    (g : ∀ i, Retried p a (ts i) (ss i) (ms i))
    (u : Paced F (inputs ts ss) (fun i => (middle p a (ts i) (ss i)).pack)
      (time a δ ts ms) (depth ts)) :
    Paced F (inputs ts ss) (fun i => (retryDay p a (ts i) (ss i)).pack)
      (time a δ ts ms) (depth ts) := by
  exact (repost Paced.input u).seq
    (paced_repeatAt (ss:=fun i => middle p a (ts i) (ss i)) ok (fun i => (g i).last))

end NR15.Route

