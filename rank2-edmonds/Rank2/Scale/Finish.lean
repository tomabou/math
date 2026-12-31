import Rank2.Scale.Setup
/-! Final extraction is a one-time cost, as is the initial compression. -/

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


theorem extract (hp : p ≤ 4*width m) :
    Verify.extractW m p (slots k) c.read (c.amount (slots k)) ≤ 2*10^9*Z^4*M*U := by
  have ht : R^4*(p:ℝ) ≤ R^4*(4*M) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (by positivity)
  have hu : Z^2*R^12 ≤ Z^3*M*U := hs.full 12 2 (by decide)
  have hv : Z*R^12 ≤ Z^2*M*U := by simpa using hs.full 12 1 (by decide)
  have hq : (slots k:ℝ) = 64*R^4 := by simp [slots]
  unfold Verify.extractW
  push_cast
  rw [hq]
  linarith only [hs.probe_full,hs.point_full,hu,hv,ht,hs.factorUp 2 4 (by decide),
    hs.factorUp 3 4 (by decide),hs.times_k 4 4 (by decide),input m k,first m k,hs.basic 4,
    hs.nonnegative 4]

theorem conclude (hp : p ≤ 4*width m) :
    Verify.concludeW m p (slots k) c.read (c.amount (slots k)) ≤ 3*10^9*Z^4*M*U := by
  unfold Verify.concludeW
  apply max_le
  · push_cast
    linarith only [input m k,first m k,hs.basic 4,hs.nonnegative 4]
  linarith only [hs.extract hp,first m k,hs.basic 4,hs.nonnegative 4]

theorem cost (hn : n ≤ 4*width m) (hp : p ≤ 4*width m) :
    c.cost δ m n p k w ≤ 4*10^9*Z^4*M*U := by
  change scanW m n p k (c.rates δ 0 m k w 0) +
    Verify.concludeW m p (slots k) c.read (c.amount (slots k)) ≤ _
  linarith only [hs.scan hn hp,hs.conclude hp,hs.nonnegative 4]

end Scale
end Rank2.Local.Improve

