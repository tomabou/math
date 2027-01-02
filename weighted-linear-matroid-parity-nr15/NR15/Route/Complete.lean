import NR15.Route.Action
import NR15.Route.Retry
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


local notation "cube₀" => radius t*radius t*radius t

theorem Ends.more (v : Ends p a t s r m) (h : m ≤ n) :
    Ends p a t s r n := by
  intro last
  obtain ⟨x,q⟩ := v last
  exact ⟨x.trans h,q⟩

theorem SpecialEnd.more (v : SpecialEnd p a t s m) (h : m ≤ n) :
    SpecialEnd p a t s n :=
  ⟨v.1.trans h,v.2⟩

theorem Allowed.more (v : Allowed p a t s m) (h : m ≤ n) :
    Allowed p a t s n :=
  ⟨v.test.more h,fun q => (v.win q).more h,fun q e => (v.special q e).more h,
    fun q e => ⟨(v.again q e).1.more h,(v.again q e).2.more h⟩⟩

theorem complete (p : Tools F δ) (g : Active a t s S₀ K) (x : Transfer a t s S₀ K r J m)
    (u : Port.Data F) :
    ∃ z n, m ≤ n ∧ Ends p a t s r n ∧ Good a t z (doneAt p a t u s r) ∧
      Stack.Pays t a.n (a.f R) P a.d a.D (z₀) z s.y.2.2 (logs (doneAt p a t u s r)) n := by
  unfold doneAt
  split
  next keep =>
    refine ⟨history t r J,m,le_rfl,fun q => (not_lt_of_ge keep q).elim,
      Or.inl ⟨u,r,S₀,J,rfl,rfl,x.2.1⟩,x.next g keep⟩
  next last =>
    obtain ⟨leave,W,ready,pay⟩ := x.endStart p g (lt_of_not_ge last)
    refine ⟨new t W,m+cube₀,Nat.le_add_right ..,fun _ => ⟨Nat.le_add_left ..,leave,W,ready⟩,
      ready.start.1,?_⟩
    rw [ready.start.2]
    exact pay

theorem special_day (g : Active a t s S₀ K) (q : (hit p a t s).1 = false)
    (h : Boundary.special t s.b = true) :
    Tested p a t s (cube₀) ∧ SpecialEnd p a t s (cube₀) ∧
      ∃ z, Good a t z (restartAt p a t s) ∧
      Stack.Pays t a.n (a.f R) P a.d a.D (z₀) z s.y.2.2 (logs (restartAt p a t s)) (cube₀) := by
  obtain ⟨test,ex,pay,w⟩ := exception_ready g q h
  refine ⟨test,⟨le_rfl,ex,_,w⟩,_,w.start.1,?_⟩
  unfold restartAt
  rw [w.start.2]
  exact pay


end NR15.Route
