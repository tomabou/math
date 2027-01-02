import NR15.Flag.RouteCost
import NR15.Tier.KwDay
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
variable {F : Type} [Field F] [DecidableEq F] {ι : Type} {δ : ℝ}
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



theorem paced_trial_small (ok : a.Ready δ)
    (tested₀ : ∀ i, Tested p a (ts i) (ss i) (ms i)) :
    Paced F (fun i => Direct.request (pitch a (ts i) (ss i).w (ss i).d)
      (ss i).n (ts i).pairs (ts i).rows (storage (ss i).y (ss i).b))
      (fun i => hit p a (ts i) (ss i)) (time a δ ts ms) (depth ts) := by
  let : ∀ i, NeZero (ss i).n := fun i => (ss i).nz
  have safe (i) := (tested₀ i).safe
  dsimp only [Anchor.admitted] at safe
  have g := Direct.pay (ns:=fun i => (ss i).n) (ex:=p.ex) (solver₁:=p.root) («R»:=p.C)
    (hs₀:=fun i => pitch a (ts i) (ss i).w (ss i).d)
    (ps:=fun i => (ts i).pairs) (ms:=fun i => (ts i).rows)
    (vs:=fun i => bid a (ts i) (ss i).w) (us₀:=fun i => storage (ss i).y (ss i).b)
    p.pos p.hot safe
  have e (i) := (tested₀ i).cost
  dsimp only [fee, Anchor.load] at e
  dsimp only [Direct.cost] at g
  have d := (within (ts:=ts) ok g).grow (U:=time a δ ts ms) 256
    (fun i => by rw [Nat.cast_ofNat];exact e i)
  dsimp only [hit,Anchor.single]
  exact d

variable {ι : Type*} {ts : ι → Stage F} {ss rs : ι → Row F} {ms js : ι → ℕ}

theorem paced_trial (ok : a.Ready δ)
    (tested₀ : ∀ i, Tested p a (ts i) (ss i) (ms i)) :
    Paced F (fun i => Direct.request (pitch a (ts i) (ss i).w (ss i).d)
      (ss i).n (ts i).pairs (ts i).rows (storage (ss i).y (ss i).b))
      (fun i => hit p a (ts i) (ss i)) (time a δ ts ms) (depth ts) := by
  let I := {j : Stage F × Row F × ℕ // Tested p a j.1 j.2.1 j.2.2}
  let f : ι → I := fun i => ⟨(ts i,ss i,ms i),tested₀ i⟩
  exact (paced_trial_small (ts:=fun j : I => j.1.1) (ss:=fun j => j.1.2.1)
    (ms:=fun j => j.1.2.2) ok (fun j => j.2)).pull f

theorem paced_hit (ok : a.Ready δ)
    (tested₀ : ∀ i, Tested p a (ts i) (ss i) (ms i)) :
    Paced F (inputs ts ss) (fun i => hit p a (ts i) (ss i)) (time a δ ts ms) (depth ts) := by
  have b := funded p a (fun i => (tested₀ i).base)
  have h := Paced.input (F:=F) (a:=inputs ts ss) (T:=time a δ ts ms) (Q:=depth ts)
  have l (i) : (radius (ts i):ℝ) ≤ time a δ ts ms i :=
    (toll_radius _).trans (toll_le p a (tested₀ i).base)
  have r := h.snd
  have u := h.fst.snd
  have m := h.fst.fst.fst.fst
  have g : Paced F (inputs ts ss) (fun i => span (ts i)) (time a δ ts ms) (depth ts) :=
    m.thenFixed ((Fixed.num 20).times (Fixed.right.inc .left)) b
  have k := compute_pitch a b l r u.fst g u.snd.snd.fst
  have y := u.snd.snd.snd.snd.snd
  have w := y.fst.pair (y.snd.fst.fst.pair y.snd.snd.snd)
  have e := k.pair (u.snd.fst.pair (m.snd.pair (m.fst.pair w)))
  exact e.seq (paced_trial ok tested₀)

theorem paced_quick (ok : a.Ready δ)
    (tested₀ : ∀ i, Tested p a (ts i) (ss i) (ms i)) :
    Paced F (inputs ts ss) (fun i => (quick p a (ts i) (ss i)).pack)
      (time a δ ts ms) (depth ts) := by
  have h := Paced.input (F:=F) (a:=inputs ts ss) (T:=time a δ ts ms) (Q:=depth ts)
  have o := paced_hit ok tested₀
  have w := h.fst.snd.snd.snd.snd.snd
  exact paced_winRow (fun i => toll_le p a (tested₀ i).base) h w.fst w.snd.snd o.snd

end NR15.Route

