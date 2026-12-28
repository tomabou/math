import GMP.Panels.ResidueRelabel
import GMP.Panels.PfRows

namespace GMP.Panels.Residue

open Matrix Finset Sum

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix X X Bit} {u : I → X} {v w : J → X}

variable {P : Type} [Fintype P] [DecidableEq P] {l : I → P → X} {c : I → P → Bit}

def coefficients (c : I → P → Bit) : Matrix I (I × P) Bit :=
  .of fun i j => if i = j.1 then c i j.2 else 0

omit [DecidableEq P] in
theorem evaluation (f : I × P → Bit) (c : I → P → Bit) (i : I) :
    ∑ j, coefficients c i j * f j = ∑ u, c i u * f (i,u) := by
  rw [Fintype.sum_prod_type]
  simp [coefficients]

omit [DecidableEq P] in
theorem two_sided (sym : ∀ x y, A x y = A y x)
    (affine : ∀ x i, A x (u i) = ∑ p, c i p * A x (l i p)) :
    A.submatrix u u = coefficients c * (A.submatrix (Function.uncurry l) (Function.uncurry l)) *
      (coefficients c).transpose := by
  ext i j
  rw [mul_apply,submatrix_apply]
  simp only [transpose_apply,mul_comm _ (coefficients _ _ _)]
  rw [evaluation]
  rw [affine]
  apply sum_congr rfl
  intro p _
  rw [mul_apply,evaluation,sym,affine]
  exact congrArg (fun z => c j p * z) (sum_congr rfl (fun q _ =>
    congrArg (fun z => c i q * z) (sym (l j p) (l i q))))

theorem choose (reg : (A.submatrix u u).det ≠ 0) (sym : ∀ x y, A x y = A y x)
    (affine : ∀ x i, A x (u i) = ∑ p, c i p * A x (l i p)) :
    ∃ f : I → P, (∀ i, c i (f i) ≠ 0) ∧
      (A.submatrix (fun i => l i (f i)) (fun i => l i (f i))).det ≠ 0 := by
  let N := A.submatrix (Function.uncurry l) (Function.uncurry l)
  have tr : N.transpose = N := by ext i j; exact sym _ _
  rw [two_sided sym affine,Pf.expand_symmetric _ _ tr] at reg
  obtain ⟨f,_,hit⟩ := exists_ne_zero_of_sum_ne_zero reg
  obtain ⟨live,good⟩ := mul_ne_zero_iff.mp hit
  have each (i : I) : coefficients c i (f i) ≠ 0 :=
    (prod_ne_zero_iff.mp live) i (mem_univ _)
  have same (i : I) : i = (f i).1 :=
    of_not_not fun bad => each i (ite_eq_right bad)
  have eq : Function.uncurry l ∘ f = (fun i => l i (f i).2) := by
    funext i
    exact congrArg (fun u => l u (f i).2) (same i).symm
  refine ⟨fun i => (f i).2,fun i => ?_,?_⟩
  · have nz := each i
    rwa [coefficients,Matrix.of_apply,ite_eq_left (same i)] at nz
  unfold N at good
  rwa [submatrix_submatrix,eq] at good
end GMP.Panels.Residue
