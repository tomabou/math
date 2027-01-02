import NR15.Flag.RouteReplant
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



variable {us : ι → Port.Data F} {vs : ∀ i, (ts i).Snapshot}
local notation "src₁" => fun i => Engine.packet (ts i) (us i)
local notation "full₁" => fun i => fullPay a δ (ts i)

theorem paced_doneAt (ok : a.Ready δ)
    (g : ∀ i, Ends p a (ts i) (ss i) (rs i) (ms i))
    (base : ∀ i, radius (ts i)*radius (ts i) ≤ ms i)
    (h : Paced F x (inputs ts ss) (time a δ ts ms) (depth ts))
    (v : Paced F x us (time a δ ts ms) (depth ts))
    (r : Paced F x (fun i => (rs i).pack) (time a δ ts ms) (depth ts)) :
    Paced F x (fun i => doneAt p a (ts i) (us i) (ss i) (rs i)) (time a δ ts ms) (depth ts) := by
  let test := fun i => decide ((ss i).w/4 < (ss i).age+1)
  have b := funded p a base
  have q := paced_lastDay b h
  have z := paced_hot b v r
  have d := paced_replant (ι:={i // test i = true}) (ts:=fun i => ts i.val)
    (rs:=fun i => rs i.val) (ms:=fun i => ms i.val) (p:=p) ok
    (fun i => g i.val (of_decide_eq_true i.property))
  have u := ((repost h r).pull (fun i : {i // test i = true} => i.val)).seq d
  have k := Paced.choose (b:=fun i => start a (ts i) (port p a (ts i) (rs i)))
    (d:=fun i => hot (us i) (rs i)) b q u (z.pull Subtype.val)
  exact k.congr (fun i => by
    by_cases c : (ss i).w/4 < (ss i).age+1
    · simp only [doneAt,c,decide_true,not_le_of_gt c,ite_true,ite_false]
    simp only [doneAt,c,decide_false,le_of_not_gt c,ite_true,Bool.false_eq_true,ite_false])

end NR15.Route

