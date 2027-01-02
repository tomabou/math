import NR15.Tier.NtDay
import NR15.Flag.RouteStart
import NR15.Flag.StackFund
import NR15.Tune.Rate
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
open NR15.Stairs.Gangway
variable {xs : ι → Data F} {z : Sheet t} {d₁ : Data F} {zs : ∀ i, Sheet (ts i)}
open NR15.Payments.Plan
variable {us : ι → Port.Data F}

set_option maxHeartbeats 1600000 in
theorem plan_accounted (p : Tools F δ) (ok : a.Ready δ)
    (hs : StepWon p a) (hp : StepPaid.{0} p a) :
    (plan p a).Accounted logs (a.payrate δ) 1 := by
  refine ⟨plan_checked hs,?_,?_,?_⟩
  · exact paced_start (ts:=fun i : Spine.Begin F a.n => i.t)
      (us:=fun i => i.u) (vs:=fun i => i.V) ok (fun i => Startable.initial i.good)
  · let I := ((plan p a).stack logs).Job
    exact paced_march (ts:=fun j : I => j.t) (zs:=fun j => sheet j.t j.s)
      (xs:=fun j => j.s.data) hs hp (fun j => j.good.2.2) (fun j => j.good.2.1)
  · let I := ((plan p a).stack logs).Final
    exact Route.paced_finish (p:=p) (ts:=fun j : I => j.t) (zs:=fun j => sheet j.t j.s)
      (xs:=fun j => j.s.data) ok (fun j => j.good.2.2) (fun j => j.good.2.1) (fun j => j.done)

theorem plan_funded (p : Tools F δ) (ok : a.Ready δ)
    (hs : StepWon p a) (hp : StepPaid.{0} p a) :
    ((plan p a).stack logs).Funded (δ+δ) 13 a.n 1 := by
  obtain ⟨k,w⟩ := a.funds (r:=plan p a) ok
    (zero_le_one.trans (Design.overhead_pos p.pos)) (fun _ => rfl)
  exact Accounted.funded w (plan_accounted p ok hs hp)

end NR15.Route
