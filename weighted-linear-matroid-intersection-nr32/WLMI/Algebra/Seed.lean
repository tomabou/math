import WLMI.Algebra.Padding
import OAI.LinearAlgebra.MatrixExponent.Integral.UpperBound

/-!
# Fixed integral formulas

The external result used here is the Lean theorem `Integral.witness`
from the OAI tensor-exponent sources included under OAI/. See LICENSES/. Its size
bound is used only for a fixed finite formula. No instruction for
evaluating a tensor or multiplying matrices is added to the model.
-/
noncomputable section
namespace WLMI.MM
open OAI.LinearAlgebra.MatrixExponent

/-- The strict gap is also what pays for the linear operations
in the recursive algorithm. -/
theorem seed (a b c s : ℕ) (gap : Rectangle.U a b c < s) :
    ∃ t d : ℕ, 2 ≤ t ∧ d < t^s ∧ Nonempty (Formula (t^a) (t^b) (t^c) d) := by
  obtain ⟨t,i,j,k,d,ht,hi,hj,hk,⟨p,q,u,h⟩,hd⟩ :=
    Integral.witness (Nat.cast_nonneg a) (Nat.cast_nonneg b) (Nat.cast_nonneg c) gap
  have hs (n : ℕ) : Integral.side t (n:ℝ) = t^n := by
    rw [Integral.side,Rectangle.side,Real.rpow_natCast, ← Nat.cast_pow,Nat.ceil_natCast]
  rw [hs] at hi hj hk
  rw [Real.rpow_natCast] at hd
  refine ⟨t,d,ht,by exact_mod_cast hd, ⟨⟨fun l x => p l (Fin.castLE hi x.1,Fin.castLE hk x.2),
    fun l y => q l (Fin.castLE hk y.1,Fin.castLE hj y.2),
    fun l z => u l (Fin.castLE hi z.1,Fin.castLE hj z.2),?_⟩⟩⟩
  intro x y z
  rw [h]
  simp only [Fin.castLE_inj]

theorem square_seed :
    ∃ t d : ℕ, 2 ≤ t ∧ d < t^5 ∧ Nonempty (Formula (t^2) (t^2) (t^2) d) :=
  seed 2 2 2 5 (by norm_num [Rectangle.U,Rectangle.benchmark])

theorem sharp_square_seed :
    ∃ t d : ℕ, 2 ≤ t ∧ d < t^2251 ∧ Nonempty (Formula (t^1000) (t^1000) (t^1000) d) :=
  seed 1000 1000 1000 2251 (by norm_num [Rectangle.U,Rectangle.benchmark])

end WLMI.MM
