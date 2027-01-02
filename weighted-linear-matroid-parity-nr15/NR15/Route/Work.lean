import NR15.Route.Fall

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

theorem paced_work (ok : a.Ready δ) (g : ∀ i, Allowed p a (ts i) (ss i) (ms i)) :
    Paced F (fun i => Engine.packet (ts i) (us i,(ss i).pack))
      (fun i => work p a (ts i) (us i) (ss i)) (T₀) (Q₀) := by
  let job := fun i => Engine.packet (ts i) (us i,(ss i).pack)
  have b := funded p a (fun i => (g i).test.base)
  have z := Paced.input (F:=F) (a:=job) (T:=T₀) (Q:=Q₀)
  have h : Paced F job (inputs ts ss) (T₀) (Q₀) :=
    (z.fst.fst.pair z.fst.snd.snd).pair z.snd
  have v := z.fst.snd.fst
  have r := h.seq (paced_hit (p:=p) (ts:=ts) (ss:=ss) (ms:=ms) ok (fun i => (g i).test))
  unfold work
  refine Paced.choose b r.fst ?_ ?_
  · let f := fun i : {i // (hit₀) i = true} => i.val
    have w := (h.pull f).seq (paced_quick (p:=p) (ts:=ts ∘ f) (ss:=ss ∘ f)
      (ms:=ms ∘ f) ok (fun i => (g (f i)).test))
    exact paced_doneAt (p:=p) (ts:=ts ∘ f) (ss:=ss ∘ f) (us:=us ∘ f) (ms:=ms ∘ f)
      (rs:=fun i => quick p a (ts (f i)) (ss (f i))) ok (fun i => (g (f i)).win i.property)
      (fun i => (g _).test.base) (h.pull f) (v.pull f) w
  · let f := fun i : {i // (hit₀) i = false} => i.val
    exact paced_fall (p:=p) (ts:=ts ∘ f) (ss:=ss ∘ f) (us:=us ∘ f) (ms:=ms ∘ f)
      ok (fun i => g (f i)) (fun i => i.property) (h.pull f) (v.pull f)


end NR15.Route
