import NR15.Flag.RouteStart
import NR15.Route.Action
import NR15.Route.EarlyPace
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

theorem paced_restartAt (ok : a.Ready δ)
    (g : ∀ i, SpecialEnd p a (ts i) (ss i) (ms i)) :
    Paced F (inputs ts ss) (fun i => restartAt p a (ts i) (ss i)) (time a δ ts ms) (depth ts) := by
  choose W v using fun i => (g i).2.2
  have e := paced_exception (p:=p) (ts:=ts) (ss:=ss) ok (fun i => (g i).2.1)
  have z := (repost (ss:=ss) Paced.input e).seq (paced_start ok v)
  exact z.mono (fun i => a.allot_mono ok.pos (g i).1)

theorem paced_replant (ok : a.Ready δ)
    (g : ∀ i, radius (ts i)*radius (ts i)*radius (ts i) ≤ ms i ∧
      Leaves p a (ts i) (rs i) ∧ ∃ V, Startable a (ts i) V (port p a (ts i) (rs i))) :
    Paced F (inputs ts rs) (fun i => start a (ts i) (port p a (ts i) (rs i)))
      (time a δ ts ms) (depth ts) := by
  choose W v using fun i => (g i).2.2
  have e := paced_port (p:=p) (ts:=ts) (ss:=rs) ok (fun i => (g i).2.1)
  exact (e.seq (paced_start ok v)).mono (fun i => a.allot_mono ok.pos (g i).1)

theorem paced_lastDay (b : Budget T) (h : Paced F x (inputs ts ss) T Q) :
    Paced F x (fun i => decide ((ss i).w/4 < (ss i).age+1)) T Q := by
  have u := h.fst.snd
  have z := (u.fst.pair u.snd.snd.snd.fst).thenFixed
    (Fixed.left.lt ((Fixed.right.inc (.num 1)).times (.num 4))) b
  exact z.congr (fun i => by change decide ((ss i).w < ((ss i).age+1)*4) = _; simp only [Nat.div_lt_iff_lt_mul (by decide : 0 < 4)])

end NR15.Route

