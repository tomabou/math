import NR15.Anchor.SpecialDay
import NR15.Anchor.SpecialPaid
import NR15.Route.Pace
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

variable {s r : Row F}
local notation "λ₀" => pitch a t s.w s.d
local notation "V₀" => shadow t s.b K
local notation "X₀" => (Port.view t s.b).chosen
local notation "S₁" => (Port.view t s.b).live
local notation "z₀" => history t s K
local notation "J₀" => index a t s
local notation "B₀" => bid a t s.w
open NR15.Stairs.Gangway
local notation "cube₀" => radius t*radius t*radius t
local notation "port₀" => Anchor.finish p t (pitch a t s.w s.d) s.n s.y s.b
variable {ts : ι → Stage F} {ss : ι → Row F}

theorem paced_leave (ok : a.Ready δ)
    (g : ∀ i, Leaving p a (ts i) (ss i).w (ss i).n (ss i).d (ss i).y (ss i).b) :
    Paced F (inputs ts ss) (fun i => Anchor.finish p (ts i)
      (pitch a (ts i) (ss i).w (ss i).d) (ss i).n (ss i).y (ss i).b)
      (fun i => fullPay a δ (ts i)) (depth ts) := by
  have h := Paced.input (F:=F) (a:=inputs ts ss)
    (T:=fun i => fullPay a δ (ts i)) (Q:=depth ts)
  have x := h.fst.snd
  have u := x.fst.pair (x.snd.fst.pair (x.snd.snd.fst.pair x.snd.snd.snd.snd.snd))
  exact (repost (ss:=ss) h u).seq (Gangway.paced_finish ok g)

theorem paced_exception (ok : a.Ready δ)
    (g : ∀ i, Exceptional p a (ts i) (ss i)) :
    Paced F (inputs ts ss) (fun i => exception_exit p a (ts i) (ss i))
      (fun i => fullPay a δ (ts i)) (depth ts) := by
  have h := Paced.input (F:=F) (a:=inputs ts ss)
    (T:=fun i => fullPay a δ (ts i)) (Q:=depth ts)
  have u := paced_leave (p:=p) (ts:=ts) (ss:=ss) ok (fun i => (g i).1)
  choose V r using fun i => (g i).2
  exact (repost (ss:=ss) h u).seq (Anchor.paced_special (vs:=V) ok r)

end NR15.Route
