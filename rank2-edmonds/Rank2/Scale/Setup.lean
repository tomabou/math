import Rank2.Scale.Total
/-! Dictionary, sorting, both complete trees, and initial write of
the history. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k


theorem count_init (m : ℕ) :
    Lens.initW m ≤ 2*(4*(1+2*m)*(6*(2*m)+1)) := by
  have hl : (Lens.tree m).count ≤ 4*(1+2*m) := by
    simpa [Line,mul_comm] using OnlineLocal.short m
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)

theorem setup_units (hp : p ≤ 4*width m) :
    setupW m p k w ≤ 2000*width m^2 + 8*width m*w + 192*k^4 := by
  have hx := Nat.mul_le_mul_right w hp
  have hy := Nat.mul_le_mul_right m hp
  have hz := count_init m
  unfold setupW fixedW Keys.pay Keys.classCost Code.matCost Shelf.initW slots
  unfold width at *
  ring_nf at hx hy hz ⊢
  omega

variable (hs : Scale c δ m k w Z)
include hs

theorem setup (hp : p ≤ 4*width m) : (setupW m p k w:ℝ) ≤ 3000*Z^4*M*U := by
  have hu : (setupW m p k w:ℝ) ≤ 2000*M^2 + 8*M*w + 192*R^4 := by
    exact_mod_cast setup_units hp
  have hz : 0 ≤ Z*M := mul_nonneg hs.nonneg (by positivity)
  have ht := mul_le_mul (size m k) hs.sort (by positivity) (posU m k)
  have hv : Z*M*U ≤ Z^4*M*U := by simpa using hs.factorUp 1 4 (by decide)
  linarith only [hu,ht,hv,hs.mm 4,hs.basic 4,hs.small (show 4 ≤ 9 by decide),hs.nonnegative 4]

theorem scan (hn : n ≤ 4*width m) (hp : p ≤ 4*width m) :
    scanW m n p k (c.rates δ 0 m k w 0) ≤ 3*10^7*Z^4*M*U := by
  change (setupW m p k w:ℝ) + Cycle.total n m k (c.r₂ δ 0 m k w 0) ≤ _
  linarith only [hs.setup hp,hs.total 0 0 hn,hs.nonnegative 4]

end Scale
end Rank2.Local.Improve
