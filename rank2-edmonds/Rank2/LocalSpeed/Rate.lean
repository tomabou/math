import Rank2.Scale.Finish
import Rank2.Scale.Loss
/-! Spend one fourth of the slack on each occurrence of the common
factor, and round up only at the boundary to the binary code. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k


theorem final_rate {C : ℝ} (hε : 0 < ε)
    (hs : Scale c (ε/4) m k w (C*M^(ε/4))) (hn : n ≤ 4*width m) (hp : p ≤ 4*width m) :
    ∃ j : ℕ, c.cost (ε/4) m n p k w ≤ j ∧
      (j:ℝ) ≤ (4*10^9*C^4+1)*M^ε*(M^2+M*R^9) := by
  have ht := hs.cost hn hp
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity),
    show ε/4*((4:ℕ):ℝ)=ε by push_cast;ring] at ht
  let B := M^ε * (M^2+M*R^9)
  let A := 4*10^9*C^4
  have hu : c.cost (ε/4) m n p k w ≤ A*B :=
    ht.trans_eq (by unfold A B burden; ring)
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (one m) hε.le)
      (le_trans (one_le_pow₀ (one m)) (le_add_of_nonneg_right (by positivity)))
  have hA : 0 ≤ A := by unfold A;positivity
  refine ⟨⌈A*B⌉₊,hu.trans (Nat.le_ceil _),?_⟩
  apply (Nat.ceil_lt_add_one (mul_nonneg hA (zero_le_one.trans hB))).le.trans
  calc
    _ ≤ (A+1)*B := by linarith only [hB]
    _ = _ := by unfold A B;ring

end Scale
end Rank2.Local.Improve

