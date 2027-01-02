import NR15.Anchor.SpecialDay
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

theorem Condition.leave_bound (p : Tools F δ)
    (g : Condition a t s S₀ K) (deadline : s.age ≤ s.w/4+1)
    (fresh : Fresh P a.d s.c) :
    Leaving p a t s.w s.n s.d s.y s.b ∧
      Discharged t s.n S₀ (V₀) (Anchor.finish p t (λ₀) s.n s.y s.b) := by
  obtain ⟨_,seat⟩ := g.seat
  exact deactivate p g.floor g.dim g.small g.well seat fresh g.safe deadline

theorem Condition.leave (p : Tools F δ)
    (g : Condition a t s S₀ K) (phase : Period t a.n s.w s.age (V₀))
    (fresh : Fresh P a.d s.c) :
    Leaving p a t s.w s.n s.d s.y s.b ∧
      Discharged t s.n S₀ (V₀) (Anchor.finish p t (λ₀) s.n s.y s.b) :=
  g.leave_bound p (Nat.le_succ_of_le phase.days) fresh

theorem Transfer.leave (p : Tools F δ) (g : Active a t s S₀ K)
    (t₁ : Transfer a t s S₀ K r J m) :
    Leaving p a t r.w r.n r.d r.y r.b ∧
      Discharged t r.n S₀ (shadow t r.b J)
        (Anchor.finish p t (pitch a t r.w r.d) r.n r.y r.b) := by
  obtain ⟨h,u,_,_,_,_,_,_,fresh,_⟩ := t₁
  have deadline : r.age ≤ r.w/4+1 := by
    rw [h]
    exact Nat.succ_le_succ g.phase.days
  exact u.leave_bound p deadline fresh

end NR15.Route
