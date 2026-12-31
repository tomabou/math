import Rank2.UniformExtension.Tables
import Mathlib.RingTheory.AlgebraTower

/-! The recursively filled matrix really is the regular representation
in the tower basis. Rows (rather than columns) are the images of basis
elements, as in Extension.coefficients. -/
set_option autoImplicit false
namespace Rank2.UniformExtension

noncomputable section
open QuadraticAlgebra Module
variable {p n : ℕ} {F : Type} [Field F] [Algebra (ZMod p) F]
variable (b : Basis (Fin n) (ZMod p) F)

def regular {p n : ℕ} {F : Type} [CommRing F] [Algebra (ZMod p) F]
    (b : Basis (Fin n) (ZMod p) F) (x : F) : Small p n :=
  Matrix.of fun i j => b.repr (b i*x) j

theorem regular_mul (x y : F) : regular b x * regular b y = regular b (x*y) := by
  ext i j
  have h := congrArg (fun t => b.repr (t*y) j) (b.sum_repr (b i*x))
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,Finsupp.finsetSum_apply,
    Finsupp.smul_apply,smul_eq_mul,mul_assoc] at h
  rw [Matrix.mul_apply]
  exact h

theorem scalar_val (t : ZMod p) : (scalar n t).val = regular b (algebraMap (ZMod p) F t) := by
  ext i j
  simp only [regular,Matrix.of_apply,scalar,grid_val]
  rw [mul_comm,← Algebra.smul_def,map_smul,Finsupp.smul_apply,b.repr_self,Finsupp.single_apply]
  split <;> simp_all

theorem one_val : (scalar n (1 : ZMod p)).val = regular b 1 := by
  rw [scalar_val b,map_one]

def nextBasis (D : F) : Basis (Fin (n*2)) (ZMod p) (Double p D) :=
  (b.smulTower (QuadraticAlgebra.basis D (linear p F))).reindex finProdFinEquiv

theorem doubled_correct (x y D : F) :
    (doubled (regular b x) (regular b y) (regular b D)).val =
      regular (nextBasis b D) ⟨x,y⟩ := by
  ext i j
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [doubled_val,regular_mul]
  simp only [entry,regular,Matrix.of_apply,nextBasis,Basis.repr_reindex_apply,
    Basis.reindex_apply,Equiv.symm_apply_apply,Basis.smulTower_repr,Basis.smulTower_apply,
    basis_repr_apply]
  fin_cases s <;> fin_cases t
  · simp
  · simp
  · simp [mul_assoc,mul_comm,mul_left_comm]
  simp
  by_cases hp : p = 2
  · simp [hp,linear,mul_add]
  simp [hp,linear]

theorem advance_correct (s : Salt p) (k : ℕ) (D : F) :
    (advance s k (regular b D)).val = regular (nextBasis b D) (successor s k D) := by
  unfold advance successor
  dsimp only
  rw [scalar_val b]
  by_cases hp : p = 2
  · rw [ite_eq_left hp, ite_eq_left hp]; exact doubled_correct ..
  rw [ite_eq_right hp, ite_eq_right hp]
  rw [one_val b]
  exact doubled_correct ..

end
end Rank2.UniformExtension
