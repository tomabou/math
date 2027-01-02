import NR15.Route.Run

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


def tally (a : Design) (t : Stage F) (s : Row F) (k l j e : ℕ) :=
  radius t*radius t*side (radius t) s.w*a.P (radius t)^j +
    radius t*l+(Port.view t s.b).live.card*k+radius t*radius t*e

/-- Margins in the same bill, respectively for scanning, updating
displayed bits, changing marked weights, and replaying logs. -/
structure Budgeted (a : Design) (t : Stage F) (s : Row F) (k l j e m : ℕ) : Prop where
  share : Quota a t s.w j m
  edits : (Port.view t s.b).live.card*k ≤ m
  marked : radius t*l ≤ m
  logs : radius t*radius t*e ≤ m

theorem billed (a : Design) (t : Stage F) (s : Row F) (k l j e : ℕ) :
    Budgeted a t s k l j e (tally a t s k l j e) := by
  unfold tally;constructor
  · constructor;omega
  all_goals omega

/-- A normal day ends at the same stack depth, with either a smaller
live set or a completed dual search. -/
def Transfer (a : Design) (t : Stage F) (s : Row F) (S₀ : Selection t.rows)
    (K : Selection t.pairs) (r : Row F) (J : Selection t.pairs) (m : ℕ) :=
  r = s.later r.c r.y r.b ∧ Condition a t r S₀ J ∧
  ∃ k l j e, m = tally a t s k l j e ∧
    Advance t a.n (a.f (radius t)) (shadow t s.b K) (Port.view t s.b).chosen
      (shadow t r.b J) (Port.view t r.b).chosen k l (a.P (radius t)^j) ∧
    Fresh (a.P (radius t)) a.d r.c ∧
    Spent (radius t) (side (radius t) s.w) (a.P (radius t)) a.d a.D
      (a.P (radius t)^j) l s.c r.c ∧
    Stack.Flow a.d s.y.2.2 r.y.2.2 (a.d+3) e

theorem Transfer.base (q : Transfer a t s S₀ K r J m) : R*R ≤ m := by
  obtain ⟨_,_,k,l,j,e,rfl,_⟩ := q
  exact (billed ..).share.base

theorem deliver (g : Active a t s S₀ K)
    {task : Reprice.Task (Ordinary.Name t.pairs S₀) s.n}
    (w : Well t b J) (v : Seat t (λ₀) 0 c task y b J)
    (z : Advance t a.n (a.f R) (V₀) X₀ (shadow t b J) (Port.view t b).chosen k l (P^j))
    (f : Fresh P a.d c)
    (p₁ : Spent R (side R s.w) P a.d a.D (P^j) l s.c c)
    (flow : Stack.Flow a.d s.y.2.2 y.2.2 (a.d+3) e) :
    Transfer a t s S₀ K (s.later c y b) J (tally a t s k l j e) :=
  ⟨rfl,⟨g.toPanel.pass,w,⟨task,v⟩,flow.next g.safe le_rfl⟩,k,l,j,e,rfl,z,f,p₁,flow⟩

theorem Transfer.next (q : Transfer a t s S₀ K r J m) (g : Active a t s S₀ K)
    (keep : s.age + 1 ≤ s.w/4) :
    Stack.Pays t a.n (a.f R) P a.d a.D (z₀) (history t r J) s.y.2.2 r.y.2.2 m := by
  obtain ⟨h,_,k,l,j,e,rfl,u,v,c,x⟩ := q
  have ht : history t r J = (z₀).later (shadow t r.b J) (Port.view t r.b).chosen r.c :=
    congrArg (fun r => history t r J) h
  rw [ht]
  exact Stack.Pays.next g.ok g.wide u v c keep x (Nat.pow_pos (a.Ppos _)) le_rfl

theorem Transfer.reset (q : Transfer a t s S₀ K r J m) (g : Active a t s S₀ K)
    (last : s.w/4 < s.age+1) (link : Same t (shadow t r.b J) W)
    (v : W.valid t.array.matrix t.charge) :
    Stack.Pays t a.n (a.f R) P a.d a.D (z₀) (new t W) s.y.2.2 Stack.empty (m+R*R*R) := by
  obtain ⟨_,_,k,l,j,e,rfl,u,_,c,x⟩ := q
  exact Stack.Pays.end_period g.ok g.wide u c last link v x (Nat.pow_pos (a.Ppos _)) le_rfl


end NR15.Route
