import NR15.Route.Start
import NR15.Anchor.BoardClose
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

theorem Active.ready (p : Tools F δ) (g : Active a t s S₀ K) :
    Leaving p a t s.w s.n s.d s.y s.b ∧
      ∃ W, Same t (V₀) W ∧ Startable a t W (Anchor.finish p t (λ₀) s.n s.y s.b) := by
  obtain ⟨l,q⟩ := g.leave p
  exact ⟨l,Startable.discharge q g.dim g.phase.past.tiny⟩

theorem Startable.of_paid
    (p : Stack.Pays t a.n (a.f R) P a.d a.D (z₀) (new t W) s.y.2.2 Stack.empty m)
    (r : Port.Ready t W S₀ u) (o : Port.Ordered u) (c : Port.Monochrome u)
    (e : Gangway.strongmono u.1.2.2.1.width S₀ u) :
    Startable a t W u := by
  obtain ⟨_,z,_⟩ := p
  exact ⟨z.ok.1.past.tiny,valid_port r,S₀,r,o,c,e⟩

theorem Transfer.ready (p : Tools F δ) (g : Active a t s S₀ K)
    (x : Transfer a t s S₀ K r J m) (last : s.w/4 < s.age+1) :
    let v := Anchor.finish p t (pitch a t r.w r.d) r.n r.y r.b
    Leaving p a t r.w r.n r.d r.y r.b ∧ ∃ W,
      Stack.Pays t a.n (a.f R) P a.d a.D (z₀) (new t W) s.y.2.2 Stack.empty (m+(cube₀)) ∧
      Startable a t W v := by
  obtain ⟨l,W,rdy,o,c,e,s⟩ := x.close p g last
  exact ⟨l,W,s,Startable.of_paid s rdy o c e⟩

theorem exception_ready (g : Active a t s S₀ K) (q : (hit p a t s).1 = false)
    (u : Boundary.special t s.b = true) :
    let W := Boundary.current p.pos t (port₀)
    let v := exception_exit p a t s
    Tested p a t s (cube₀) ∧ Exceptional p a t s ∧
      Stack.Pays t a.n (a.f R) P a.d a.D (z₀) (new t W) s.y.2.2 Stack.empty (cube₀) ∧
      Startable a t W v := by
  obtain ⟨b,e,s,_,rdy,o,c,ink⟩ := exception_day g q u
  exact ⟨b,e,s,Startable.of_paid s rdy o c ink⟩

end NR15.Route
