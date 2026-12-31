import Rank2.Scale.Bank
import Rank2.Scale.Sweep

/-! The amortized per-pass and per-request rates. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k

variable (hs : Scale c δ m k w Z)
include hs


theorem extra (d b : ℕ) :
    R^2*Round.budget m k (c.r₁ d m k w b) ≤ 10000*Z^2*U := by
  calc
    _ ≤ R^2*(10000*Z^2*R^6) := mul_le_mul_of_nonneg_left (hs.budget d b) (by positivity)
    _ = 10000*Z^2*R^8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.small (by decide)) (by positivity)

theorem overhead (d b : ℕ) :
    R^2*Cycle.overhead m k (c.r₂ δ d m k w b) ≤ 70000*Z^2*M*U := by
  have hl := mul_le_mul (m_le m) (hs.extra d (c.rowH d m k b))
    (by have hu := hs.read
        unfold Round.budget Round.running Round.price Lens.price
        dsimp only [Pack.r₁]
        positivity) (by positivity)
  have ht := mul_le_mul (m_le m) ((hs.small (show 2 ≤ 9 by decide)).trans (hs.plain 2))
    (by positivity) (by positivity)
  unfold Cycle.overhead
  change R^2*(6*m*Round.budget _ _ (c.r₁ d m k w (c.rowH d m k b))+246*m) ≤ _
  linarith only [hl,ht,mul_nonneg (show 0 ≤ M by positivity)
    (mul_nonneg (show 0 ≤ Z^2 by positivity) (posU m k))]

theorem request (d b : ℕ) :
    Round.requestCost m k (c.r₁ d m k w b) ≤ 70000*Z^2*U := by
  unfold Round.requestCost
  rw [Nat.cast_pow]
  have hv : (c.r₁ d m k w b).sort = w := rfl
  rw [hv]
  linarith only [hs.extra d b,hs.join d b,hs.renewal,hs.once 2 (by decide),
    hs.plain 2,first m k,input m k]

end Scale
end Rank2.Local.Improve
