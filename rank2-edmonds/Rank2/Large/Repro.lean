import Rank2.Large.Scheme
import Rank2.OnlineMatrix.Powers

/-! A single ordered multiplication and elimination family at each
integer scale. All dimensions use the same two finite formulae. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Scheme
open Online
variable {k z r G : ℕ}

def ofOrdinal (hm : Ordinal.Square r) (he : Ordinal.Eliminate r G) (hr : 13 ≤ r)
    (hk : k ≤ 4096) (hz : 9*k ≤ 4*z) :
    Scheme (r^k) (r^(z+2)) (r^(k+1)) (G*(4*r^k)) := by
  have hr' : 0 < r := by omega
  refine ⟨Nat.pow_pos hr',?_,
    fun {I J S} _ _ _ _ _ _ => Ordinal.product Ordinal.block (r^k) I J S,
    fun {I J} _ _ _ _ => Ordinal.inverse Ordinal.block (r^k) I J,
    fun {I J S} _ _ _ _ _ _ => hm k z hk hz I J S,
    fun {I J} _ _ _ _ => he k z hk hz I J⟩
  have ht : 13 ≤ r^2 := hr.trans (Nat.le_self_pow (by decide) _)
  rw [← pow_add,pow_add r z 2,Nat.mul_comm 13]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hr' (by omega)) ht

end Rank2.Large.Scheme
