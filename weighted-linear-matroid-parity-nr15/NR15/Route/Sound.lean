import NR15.Route.Early
import NR15.Route.Complete
import NR15.Route.Step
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


local notation "cube₀" => radius t*radius t*radius t

theorem work_sound (p : Tools F δ) (high : 2 ≤ a.c) (g : Current a t s S₀ K) (u : Port.Data F) :
    ∃ z m, Allowed p a t s m ∧ Good a t z (work p a t u s) ∧
      Stack.Pays t a.n (a.f R) P a.d a.D (z₀) z s.y.2.2 (logs (work p a t u s)) m := by
  unfold work
  split
  next yes =>
    obtain ⟨J,m,tr,test⟩ := landed g.toActive yes
    obtain ⟨z,n,h,e,v,q⟩ := complete p g.toActive tr u
    have no : (hit p a t s).1 ≠ false := by rw [yes];decide
    exact ⟨z,n,⟨test.more h,fun _ => e,fun r => (no r).elim,fun r => (no r).elim⟩,v,q⟩
  next no =>
    have q := Bool.eq_false_iff.mpr no
    split
    next sp =>
      obtain ⟨test,e,z,v,y⟩ := special_day g.toActive q sp
      exact ⟨z,_,⟨test,fun r => (no r).elim,fun _ _ => e,
        fun _ r => (Bool.eq_false_iff.mp r sp).elim⟩,v,y⟩
    next ordinary =>
      obtain ⟨J,m,tr,test⟩ := retried high g q (Bool.eq_false_iff.mpr ordinary)
      obtain ⟨z,n,h,e,v,y⟩ := complete p g.toActive tr u
      exact ⟨z,n,⟨test.first.more h,fun r => (no r).elim,fun _ r => (ordinary r).elim,
        fun _ _ => ⟨test.more h,e⟩⟩,v,y⟩

theorem step_sound (p : Tools F δ) (ok : a.Ready δ) (high : 2 ≤ a.c)
    (g : Active a t s S₀ K) (u : Port.Data F) :
    ∃ z m, Score p a t s m ∧ Good a t z (step p a t u s) ∧
      Stack.Pays t a.n (a.f R) P a.d a.D (z₀) z s.y.2.2 (logs (step p a t u s)) m := by
  unfold step
  split
  next stay =>
    obtain ⟨z,m,v,h,q⟩ := work_sound p high ⟨g,stay⟩ u
    exact ⟨z,m,⟨v.test.base,fun _ => v,fun e => (not_le_of_gt stay e).elim⟩,h,q⟩
  next late =>
    obtain ⟨leave,W,r,S₂,J,_,_,w,_,ready,_,lift⟩ := g.early p ok (le_of_not_gt late)
    have eq : reset p a t s = r := by rw [reset,w,Row.round]
    obtain ⟨z,m,v,h,q⟩ := work_sound p high ready (port p a t s)
    refine ⟨z,cube₀+m,⟨v.test.base.trans (Nat.le_add_left ..),fun e => (late e).elim,
      fun _ => ⟨Nat.le_add_right ..,leave,g.can_replant p,?_,?_⟩⟩,?_,?_⟩
    · rw [eq,w]
    · rw [eq];exact v.more (Nat.le_add_left ..)
    · rw [eq];exact h
    · rw [eq];exact lift _ _ _ q


end NR15.Route
