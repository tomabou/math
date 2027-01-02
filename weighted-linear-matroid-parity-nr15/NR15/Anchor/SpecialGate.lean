import NR15.Anchor.SpecialStart
import NR15.Route.Test
import NR15.Flag.ExitPaid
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

theorem Active.full_quota (g : Active a t s S₀ K) :
    Quota a t s.w 0 (cube₀) := by
  have r := Terrain.positive t
  have x : 1 ≤ cutoff R := by unfold cutoff; omega
  have w : 1 < s.w := lt_of_le_of_lt x g.floor.rich
  refine ⟨?_⟩
  rw [pow_zero,mul_one]
  exact Nat.mul_le_mul_left _ (show R/s.w+1 ≤ R from Nat.div_lt_self r w)

theorem Active.leave (p : Tools F δ) (g : Active a t s S₀ K) :
    Leaving p a t s.w s.n s.d s.y s.b ∧
      Discharged t s.n S₀ (V₀) (Anchor.finish p t (λ₀) s.n s.y s.b) := by
  obtain ⟨_,state⟩ := g.seat
  exact deactivate p g.floor g.dim g.small g.well state g.fresh g.safe
    (Nat.le_succ_of_le g.phase.days)

theorem exception_input (g : Active a t s S₀ K) (q : (hit p a t s).1 = false)
    (u : Boundary.special t s.b = true) :
    Tested p a t s (cube₀) ∧ Leaving p a t s.w s.n s.d s.y s.b ∧
      Boundary.Retry t (V₀) (port₀) a.n := by
  obtain ⟨idle,paid⟩ := missed g q
  obtain ⟨ready,done⟩ := g.leave p
  exact ⟨paid _ _ g.full_quota,ready,special_retry g.phase.past idle done u⟩

end NR15.Route
