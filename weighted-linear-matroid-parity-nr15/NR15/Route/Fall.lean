import NR15.Route.Action
import NR15.Flag.RouteDone
import NR15.Flag.RouteRetry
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


variable {us : ι → Port.Data F}
local notation "T₀" => time a δ ts ms
local notation "Q₀" => depth ts
local notation "flag₀" => fun i => Boundary.special (ts i) (ss i).b
local notation "hit₀" => fun i => (hit p a (ts i) (ss i)).1

theorem paced_special (v₀ : ∀ i, Boundary.toll (ts i) ≤ T i)
    (h : Paced F x (inputs ts ss) T Q) :
    Paced F x (flag₀) T Q := by
  have z := h.fst.snd.snd.snd.snd.snd.snd.snd
  have b := repost (ts:=ts) (ss:=ss) h z
  exact b.seq (((Boundary.paid_special ts (fun i => (ss i).b)).mono v₀).paced Q)

theorem paced_fall (ok : a.Ready δ) (g : ∀ i, Allowed p a (ts i) (ss i) (ms i))
    (no : ∀ i, (hit₀) i = false)
    (h : Paced F x (inputs ts ss) (T₀) (Q₀)) (v : Paced F x us (T₀) (Q₀)) :
    Paced F x (fun i => if Boundary.special (ts i) (ss i).b then restartAt p a (ts i) (ss i)
      else doneAt p a (ts i) (us i) (ss i) (retryDay p a (ts i) (ss i))) (T₀) (Q₀) := by
  have b := funded p a (fun i => (g i).test.base)
  have r := paced_special (ts:=ts) (ss:=ss) (fun i => toll_le p a (g i).test.base) h
  refine Paced.choose b r ?_ ?_
  · let f := fun i : {i // (flag₀) i = true} => i.val
    exact (h.pull f).seq (paced_restartAt (p:=p) (ts:=ts ∘ f) (ss:=ss ∘ f)
      (ms:=ms ∘ f) ok (fun i => (g (f i)).special (no _) i.property))
  · let f := fun i : {i // (flag₀) i = false} => i.val
    have a₁ (i : {i // (flag₀) i = false}) := (g (f i)).again (no _) i.property
    have w := (h.pull f).seq (paced_retryDay (p:=p) (ts:=ts ∘ f) (ss:=ss ∘ f)
      (ms:=ms ∘ f) ok (fun i => (a₁ i).1))
    exact paced_doneAt (p:=p) (ts:=ts ∘ f) (ss:=ss ∘ f) (us:=us ∘ f) (ms:=ms ∘ f)
      (rs:=fun i => retryDay p a (ts (f i)) (ss (f i))) ok (fun i => (a₁ i).2)
      (fun i => (g _).test.base) (h.pull f) (v.pull f) w


end NR15.Route
