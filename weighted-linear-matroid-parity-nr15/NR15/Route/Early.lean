import NR15.Route.Replant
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

theorem Active.early (p : Tools F δ) (ok : a.Ready δ) (g : Active a t s S₀ K)
    (late : a.d ≤ index a t s+a.D) :
    Leaving p a t s.w s.n s.d s.y s.b ∧
    ∃ W : t.Snapshot, ∃ r : Row F, ∃ S₂ J,
      Same t (V₀) W ∧ Startable a t W (port p a t s) ∧
      birth a t (port p a t s) = r.pack ∧ new t W = history t r J ∧
      Current a t r S₂ J ∧ r.y.2.2 = Stack.empty ∧
      ∀ z E m, Stack.Pays t a.n (a.f R) P a.d a.D (history t r J) z r.y.2.2 E m →
        Stack.Pays t a.n (a.f R) P a.d a.D (z₀) z s.y.2.2 E ((cube₀)+m) := by
  obtain ⟨leave,W,same,start⟩ := g.ready p
  have pp := a.Ppos R
  have small := depth_room ok
  have power := (a.scale (Terrain.positive t)).1
  have phase := (Ages.reseed (c:=s.c) g.phase same start.valid pp small power late (a.f R) X₀).1
  have wide : (new t W).wide := by
    change cutoff R < W.live.card
    rw [← same.live]
    exact g.rich
  obtain ⟨r,L,J,code,eq,cond,empty⟩ := start.born wide
  refine ⟨leave,W,r,L,J,same,start,code,eq,cond.first ok eq phase wide,empty,?_⟩
  intro z E m v
  rw [← eq,empty] at v
  exact Stack.Pays.before same start.valid g.ok pp small power late v

end NR15.Route
