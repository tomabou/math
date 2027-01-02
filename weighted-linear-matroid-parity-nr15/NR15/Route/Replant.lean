import NR15.Route.Birth
import NR15.Route.Restart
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

def port (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  Anchor.finish p t (pitch a t s.w s.d) s.n s.y s.b

theorem Transfer.endStart (p : Tools F δ) (g : Active a t s S₀ K)
    (x : Transfer a t s S₀ K r J m) (last : s.w/4 < s.age+1) :
    Leaving p a t r.w r.n r.d r.y r.b ∧ ∃ W,
      Startable a t W (port p a t r) ∧
      Stack.Pays t a.n (a.f R) P a.d a.D (z₀) (new t W) s.y.2.2 Stack.empty (m+(cube₀)) := by
  obtain ⟨l,W,q,r⟩ := x.ready p g last
  exact ⟨l,W,r,q⟩

theorem depth_room (ok : a.Ready δ) : a.D < a.d := by
  have l := ok.deep
  exact lt_of_lt_of_le (by omega : a.D < 4*a.D) (Nat.mul_le_mul_right a.D l)

theorem fresh_index (a : Design) (t : Stage F) :
    latest (a.P (radius t)) Ages.fresh a.d = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  exact (Nat.not_le_of_gt (Nat.pow_pos (a.Ppos _))) (Tenure.ran h)

theorem Condition.first (ok : a.Ready δ) (g : Condition a t s S₀ K)
    (eq : new t V = history t s K) (phase : Period t a.n V.live.card 0 V)
    (wide : (new t V).wide) :
    Current a t s S₀ K := by
  have closed : (new t V).ok a.n P a.d := ⟨phase,fun _ _ => Nat.zero_le _⟩
  have c : s.c = Ages.fresh := congrArg Sheet.clocks eq.symm
  rw [eq] at closed wide
  refine ⟨⟨g,closed.1,closed.2,wide⟩,?_⟩
  rw [index,c,fresh_index,zero_add]
  exact depth_room ok

end NR15.Route
