import NR15.Root.Batch
import NR53.SpinRoot

/-! Transfer the physical NR53 principal pivot to the elimination
relation. A sublist of the unpivoted axes suffices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Schur
open NR53 NR53.Skew NR53.Wedge Matrix Finset
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {A B C : Matrix I I F} {P Q R S T : Finset I} {X : List I} {z b : ℕ}

def chosen (X : List I) : ↥X.toFinset ≃ Spin.Chosen X where
  toFun i := ⟨i.val,List.mem_toFinset.mp i.property⟩
  invFun i := ⟨i.val,List.mem_toFinset.mpr i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pivot_regular : Nonsingular A X.toFinset ↔ Regular (Spin.corner A X) := by
  rw [nonsingular_iff,regular_iff,regular_iff]
  exact Matrix.isUnit_submatrix_equiv (A := Spin.corner A X) (chosen X) (chosen X)

theorem from_pivot (alt : Alt A) (reg : Regular (Spin.corner A X))
    (m : Spin.Principal X A B) (dis : Disjoint X.toFinset S) :
    Eliminated A X.toFinset B S := by
  apply of_residual (pivot_regular.mpr reg) dis
  intro i hi j hj
  have rest (k : I) (hk : k ∈ S) : k ∉ X := fun h =>
    disjoint_left.mp dis (List.mem_toFinset.mpr h) hk
  let r : Spin.Rest X := ⟨i,rest i hi⟩
  let t : Spin.Rest X := ⟨j,rest j hj⟩
  have entry : B i j = A i j +
      ((Spin.cross A X)ᵀ * (Spin.corner A X)⁻¹ * Spin.cross A X) r t :=
    congrArg (fun N : Matrix (Spin.Rest X) (Spin.Rest X) F => N r t) m.last
  have bl : block A X.toFinset =
      (Spin.corner A X).submatrix (chosen X) (chosen X) := rfl
  rw [entry,residual,Matrix.sub_apply,sub_eq_add_neg,left,bl,Matrix.inv_submatrix_equiv,
    Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_neg_distrib]
  congr 1
  symm
  apply Fintype.sum_equiv (chosen X)
  intro l
  rw [← neg_mul,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_neg_distrib]
  change (∑ k : ↥X.toFinset, -(A i k.val * (Spin.corner A X)⁻¹ (chosen X k) (chosen X l))) *
    A l.val j = (∑ k : Spin.Chosen X, A k.val i * (Spin.corner A X)⁻¹ k (chosen X l)) *
    A l.val j
  congr 1
  apply Fintype.sum_equiv (chosen X)
  intro k
  rw [alt.entry i k.val,neg_mul,neg_neg]
  rfl

theorem Batch.spin (a : Batch A Q X.toFinset R z b)
    (e : Eliminated A Q B S)
    (alt : Alt B) (reg : Regular (Spin.corner B X)) (m : Spin.Principal X B C)
    (p : X.toFinset ⊆ S) (t : T ⊆ S) (d : Disjoint X.toFinset T) :
    Eliminated A R C T :=
  a.advance e (from_pivot alt reg m d) p t

end NR15.Root.Schur
