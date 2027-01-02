import NR15.Flag.RouteOpen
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

theorem paced_start (ok : a.Ready δ) (g : ∀ i, Startable a (ts i) (vs i) (us i)) :
    Paced F (src₁) (fun i => start a (ts i) (us i)) (full₁) (depth ts) := by
  let hotAt := fun i => decide (cutoff (radius (ts i)) < (Port.view (ts i) (us i).2).live.card)
  have b : Budget (full₁) := fun i => (toll_one _).trans (open_toll a _ ok)
  have h := Paced.input (F:=F) (a:=(src₁)) (T:=(full₁)) (Q:=depth ts)
  have r := paced_begin_test ok ts us
  have u := h.fst.snd
  have c := paced_cold b u
  have v := ((Fixed.bit (F:=F) true).paid (src₁) b).paced (depth ts)
  have k := paced_born (ι:={i // hotAt i = true}) (vs:=fun i => vs i.val)
    (ts:=fun i => ts i.val) (us:=fun i => us i.val) ok
    (fun i => g i.val) (fun i => (g i.val).test.mp (of_decide_eq_true i.property))
  have z := Paced.choose (b:=fun i => (true,us i,birth a (ts i) (us i)))
    (d:=fun i => cold (us i)) b r
    ((v.pull Subtype.val).pair ((u.pull Subtype.val).pair k)) (c.pull Subtype.val)
  exact z.congr (fun i => by simp only [start, decide_eq_true_eq])

end NR15.Route

