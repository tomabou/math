import Rank2.Scale.Charge
import Rank2.Scale.Power

/-! One new ledger entry has a component of cost k⁶ times the
amortized address growth O(k³ log k). -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k


theorem read_bound (hk : 0 < k) : Shelf.readW k ≤ 200000*k^8 := by
  have hh := Nat.pow_le_pow_right hk (show 4 ≤ 8 by decide)
  have hp : 1 ≤ k^8 := pow_pos hk _
  have h₃ := Nat.pow_le_pow_right hk (show 3 ≤ 8 by decide)
  have h₆ := Nat.pow_le_pow_right hk (show 6 ≤ 8 by decide)
  have h₇ := Nat.pow_le_pow_right hk (show 7 ≤ 8 by decide)
  unfold Shelf.readW Shelf.fetchW Layout.Seat.fee Layout.Seat.gatherW Layout.Seat.time
    Meter.cost Meter.bill Meter.issueW Code.matCost slots strip packet
  ring_nf;omega

variable (hs : Scale c δ m k w Z)
include hs

theorem mass_le : (mass k:ℝ) ≤ 8*Z := by
  unfold mass;push_cast;linarith only [hs.log]

theorem rate_le : (rate k:ℝ) ≤ 96*Z*R^3 := by
  unfold rate History.credit ticket strip packet
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hs.mass_le (show 0 ≤ R^3 by positivity)]

theorem bank_le : (bank k:ℝ) ≤ 64*Z*R^4 := by
  unfold bank History.credit ticket strip packet
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hs.mass_le (show 0 ≤ R^4 by positivity)]

theorem grow_le : costUnit c.update δ k * rate k ≤ 405600*Z^3*R^9 :=
  (mul_le_mul hs.unitCost hs.rate_le (by positivity) (by positivity)).trans_eq (by ring)

theorem toll_le : toll c.update δ k ≤ 10^6*Z^3*U := by
  have hr : (Shelf.readW k:ℝ) ≤ 200000*R^8 := by exact_mod_cast read_bound hs.pos
  have hv : Z^2*R^9 ≤ Z^3*U :=
    (mul_le_mul_of_nonneg_left (nine ..) (by positivity)).trans (hs.up _ _ (by decide))
  have hg : Z^3*R^9 ≤ Z^3*U :=
    mul_le_mul_of_nonneg_left (nine ..) (by have := hs.nonneg;positivity)
  have hx : (slots k:ℝ) = 64*R^4 := by simp [slots]
  unfold toll History.base
  rw [hx]
  linarith only [hr,hs.fixedCost,hs.grow_le,hv,hg,hs.small (show 8 ≤ 9 by decide),
    hs.small (show 4 ≤ 9 by decide),first m k,hs.plain 3]

theorem perRequest (d b : ℕ) :
    Cycle.perRequest m k (c.r₂ δ d m k w b) ≤ 2*10^6*Z^3*U := by
  unfold Cycle.perRequest
  change Round.requestCost m k (c.r₁ d m k w (c.rowH d m k b)) + 32*m +
    toll c.update δ k ≤ _
  linarith only [hs.request d (c.rowH d m k b),hs.toll_le,hs.up 2 3 (by decide),
    input m k,hs.plain 3,first m k]

end Scale
end Rank2.Local.Improve
