import Rank2.Dense.Checked
import Rank2.Dense.Solver
import Rank2.Precision.Length

/-! Binary dimensions and the signed lengths of all input numerators
and denominators. As for the factor interface, certify every operation
on the selected branch including unnormalized integer products. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dense
open Polynomial Precision

variable {n p m b : ℕ}

def binary (a : Buffers n p m ℚ) : ℕ :=
  1+n.size+p.size+m.size+∑ i, matrixLength (Matrix.of (a i))

theorem length_le (a : Buffers n p m ℚ) : length a ≤ binary a :=
  Nat.add_le_add (by omega : 1 ≤ 1+n.size+p.size+m.size)
    (Finset.sum_le_sum fun i _ => entry_length _)

theorem dimension_le (a : Buffers n p m ℚ) : (2+n+p+m).size ≤ binary a + 3 := by
  let u := binary a
  have hn : n < 2^u := Nat.size_le.mp (by unfold u binary; omega)
  have hp : p < 2^u := Nat.size_le.mp (by unfold u binary; omega)
  have hm : m < 2^u := Nat.size_le.mp (by unfold u binary; omega)
  change (2+n+p+m).size ≤ u+3
  rw [Nat.size_le,pow_add]
  norm_num
  omega

def Covers (q : Algorithm n p m) (a : Buffers n p m ℚ) (b : ℕ) : Prop :=
  Stored b (Buffers n p m) a ∧ (q.run bits a).peak ≤ b ∧ Walk b q a ∧
  Stored b (Both Index (Mask m)) (q.run bits a).val

theorem covers {P : ℕ[X]} {q : Algorithm n p m} (hq : Checked (2+n+p+m) q)
    (a : Buffers n p m ℚ) (hp : (q.run bits a).peak ≤ P.eval (length a)) :
    Covers q a ((Precision.bound P).eval (binary a)) := by
  rw [Precision.bound,eval_add,eval_add,eval_X,eval_C]
  have hb := length_le a
  have hl := hp.trans (eval_le P hb)
  have hs := dimension_le a
  have hi : Stored (P.eval (binary a) + binary a + 3) (Buffers n p m) a :=
    fun k i j => Precision.scalar ((low a k i j).trans (by omega))
  exact ⟨hi,by omega,hq.walk (by omega) hi (by omega)⟩

end Rank2.Audit.Dense
