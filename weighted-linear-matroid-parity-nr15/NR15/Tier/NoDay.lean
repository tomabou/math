import NR15.Tier.NnDay
import NR15.Tier.NmDay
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

open NR15.Stairs.Concourse

theorem paced_bridge (ok : a.Ready δ) (g : ∀ i, Crossed p a (ts i) (ss i) (ms i)) :
    Paced F (inputs ts ss) (fun i => bridge p a (ts i) (ss i)) (time a δ ts ms) (depth ts) := by
  let I := {j : Stage F × Row F × ℕ // Crossed p a j.1 j.2.1 j.2.2}
  let f : ι → I := fun i => ⟨(ts i,ss i,ms i),g i⟩
  let T' : I → ℝ := fun j => 1024*a.allot δ j.1.1 j.1.2.2
  have l (j : I) : (radius j.1.1:ℝ) ≤ T' j := by
    have h := (toll_radius _).trans (toll_le p a j.2.quota.base)
    exact h.trans (le_mul_of_one_le_left (le_trans (by positivity) h) (by norm_num))
  have b := Anchor.paced_reopen (solver:=p) (ts:=fun j : I => j.1.1) (ws:=fun j => j.1.2.1.w)
    (ns:=fun j => j.1.2.1.n) (ds:=fun j => j.1.2.1.d) (cs:=fun j => j.1.2.1.c)
    (ys:=fun j => j.1.2.1.y) (bs:=fun j => j.1.2.1.b) ok l (fun j => j.2.openCost)
  have z := Paced.input (F:=F) (a:=inputs ts ss) (T:=time a δ ts ms) (Q:=depth ts)
  have h := z.fst.snd
  have x := h.fst.pair (h.snd.fst.pair (h.snd.snd.fst.pair h.snd.snd.snd.snd))
  exact (repost z x).seq ((b.pull f).grow 1024 (fun i => by
    change 1024*a.allot δ (ts i) (ms i) ≤ (↑(1024:ℕ):ℝ)*a.allot δ (ts i) (ms i)
    norm_num))

theorem paced_renewal (g : ∀ i, Crossed p a (ts i) (ss i) (ms i))
    (h : Paced F x cs (time a δ ts ms) Q) :
    Paced F x (fun i => revise a.d 0 1 (cs i)) (time a δ ts ms) Q := by
  have b := funded (ts:=ts) (ms:=ms) p a (fun i => (g i).quota.base)
  have l (i) : (a.d:ℝ) ≤ time a δ ts ms i :=
    (g i).quota.limit p.pos p.small (Nat.le_succ _)
  have u : Fixed F (fun y : Mem ℕ × ℕ => if y.2 < 0 then 0 else y.1 y.2 + 1) := by circuit
  exact h.thenPaid ((Fixed.num a.d).payTab (.num 0) u _ b l)

set_option maxHeartbeats 1800000 in
theorem paced_middle (ok : a.Ready δ) (g : ∀ i, Crossed p a (ts i) (ss i) (ms i)) :
    Paced F (inputs ts ss) (fun i => (middle p a (ts i) (ss i)).pack)
      (time a δ ts ms) (depth ts) := by
  have z := Paced.input (F:=F) (a:=inputs ts ss) (T:=time a δ ts ms) (Q:=depth ts)
  have h := z.fst.snd
  have v := paced_live z (fun i => toll_le p a (g i).quota.base)
  have u := paced_bridge ok g
  have c := paced_renewal g u.snd.fst
  have x := h.fst.pair (h.snd.fst.pair (h.snd.snd.fst.pair (u.fst.pair
    (u.snd.snd.fst.pair (u.snd.snd.snd.pair v)))))
  have w := (repost z x).seq (paced_follow (ts:=ts)
    (ws:=fun i => (ss i).w) (ns:=fun i => (ss i).n) (ds:=fun i => (ss i).d)
    (is:=fun i => (bridge p a (ts i) (ss i)).1)
    (ys:=fun i => (bridge p a (ts i) (ss i)).2.2.1)
    (bs:=fun i => (bridge p a (ts i) (ss i)).2.2.2)
    (vs:=fun i => (Port.view (ts i) (ss i).b).live.card)
    (js:=fun i => index a (ts i) (ss i)) (ms:=ms)
    ok (fun i => (g i).nextCost) (fun i => (g i).quota) (fun i => (g i).early))
  exact h.fst.pair (h.snd.fst.pair (h.snd.snd.fst.pair
    (h.snd.snd.snd.fst.pair (c.pair w))))

end NR15.Route
