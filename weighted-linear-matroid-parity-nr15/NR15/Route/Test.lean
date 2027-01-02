import NR15.Route.Ticket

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

open NR15.Root.Solo NR15.Root.Solo.Relaunch

/-- The call is allowed by the data structure and by this day's budget. -/
structure Tested (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) (m : ℕ) : Prop where
  safe : admitted p t (pitch a t s.w s.d) s.n (bid a t s.w) s.y s.b
  base : radius t*radius t ≤ m
  cost : Direct.regular δ (pitch a t s.w s.d).N (pitch a t s.w s.d).H
    ((pitch a t s.w s.d).width 0) (bid a t s.w) (fee p a t s) ≤ 256*a.allot δ t m

theorem Tested.more (g : Tested p a t s m) (u : m ≤ n) : Tested p a t s n :=
  ⟨g.safe,g.base.trans u,g.cost.trans (mul_le_mul_of_nonneg_left (a.allot_mono p.pos u)
    (by norm_num))⟩

theorem tested (g : Active a t s S₀ K) (x : Quota a t s.w j m)
    (v : (V₀).live.card*k ≤ m) (l : fee p a t s ≤ 2*k+2*((2*(H*H))/(λ₀).a)) :
    Tested p a t s m :=
  ⟨(g.act p).1,x.base,x.direct p.pos p.small g.tiny v l⟩

theorem missed (g : Active a t s S₀ K) (q : (hit p a t s).1 = false) :
    Boundary.Idle t (V₀) ∧ ∀ j m, Quota a t s.w j m → Tested p a t s m := by
  have u := (g.act p).2.2
  rw [ite_eq_right (by rw [q];decide)] at u
  refine ⟨u.2,fun j m x => tested (k:=0) g x (by simp) ?_⟩
  rw [u.1]
  exact Nat.zero_le _

def winRow (t : Stage F) (s : Row F) (c : Mem ℕ) (b : Port.Book F)
    (out : Direct.Storage F) : Row F :=
  s.later c out.1 (Ride.trim t (recover t b out))

def quick (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  winRow t s s.c s.b (hit p a t s).2

theorem landed (g : Active a t s S₀ K) (q : (hit p a t s).1 = true) :
    ∃ J m, Transfer a t s S₀ K (quick p a t s) J m ∧ Tested p a t s m := by
  have u := (g.act p).2.2
  rw [ite_eq_left q] at u
  obtain ⟨task,J,win,v,same,flow,price⟩ := u
  obtain ⟨step,w⟩ := Ages.finished g.phase.past g.rich (factor a t) g.pending g.well.prepared
    win same
  let z := recover t s.b (hit p a t s).2
  let k₁ := distance X₀ (Port.view t z).chosen
  let l₁ := distance (V₀).marks (Port.view t z).marks
  have r := billed a t s k₁ l₁ 0 0
  refine ⟨J,tally a t s k₁ l₁ 0 0,?_,tested g r.share r.edits price⟩
  refine deliver (j:=0) g w v.trimmed ?_ g.fresh ?_ ?_
  · rw [pow_zero];exact step
  · rw [pow_zero];exact Tenure.stable ..
  · rw [flow];exact (Stack.Flow.advanced ..).mono (by omega) le_rfl


end NR15.Route
