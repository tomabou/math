import Rank2.Scale.Toll
import Rank2.Scale.Outer
/-! Cost of all passes at once, including the initial reserves. -/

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


theorem stored :
    costUnit c.update δ k * bank k ≤ 270400 * Z^4 * M * U := by
  have hb := mul_le_mul hs.unitCost hs.bank_le (by positivity) (by positivity)
  have he : Z^3*R^10 ≤ Z^4*M*U := hs.full 10 3 (by decide)
  linarith only [hb,he]

theorem nonnegative (j : ℕ) : 0 ≤ Z^j*M*U := le_trans (posU ..) (hs.basic j)

theorem initial (d b : ℕ) (hn : n ≤ 4*width m) :
    Cycle.initial n m k (c.r₂ δ d m k w b) ≤ 15000000*Z^4*M*U := by
  have hz := hs.nonneg
  have hp := mul_le_mul_of_nonneg_left (hs.perRequest d b) (show 0 ≤ (m:ℝ) by positivity)
  have hu := mul_le_mul_of_nonneg_left (hs.edit hn d b) (show 0 ≤ (m:ℝ) by positivity)
  have hm := pow_le_pow_left₀ (by positivity) (m_le m) 2
  have hm' (j : ℕ) := mul_le_mul_of_nonneg_right (m_le m)
    (mul_nonneg (show 0 ≤ Z^j by positivity) (posU m k))
  have he : (c.r₂ δ d m k w b).scale = c.update := rfl
  have he' : (c.r₂ δ d m k w b).slack = δ := rfl
  unfold Cycle.initial
  rw [he,he']
  linarith only [hs.stored,hp,hu,hm,hm' 3,hm' 2,input m k,hs.basic 4,
    hs.mm 4,hs.factorUp 3 4 (by decide),hs.factorUp 2 4 (by decide),hs.nonnegative 4]

theorem total (d b : ℕ) (hn : n ≤ 4*width m) :
    Cycle.total n m k (c.r₂ δ d m k w b) ≤ 2*10^7*Z^4*M*U := by
  unfold Cycle.total
  rw [Nat.cast_pow]
  linarith only [hs.initial d b hn,hs.overhead d b,hs.factorUp 2 4 (by decide),hs.nonnegative 4]

end Scale
end Rank2.Local.Improve

