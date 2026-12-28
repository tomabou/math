import GMP.Panels.ResidueGrade

namespace GMP.Panels.Residue

open Matrix Finset Sum

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix X X Bit} {u : I → X} {v w : J → X}

noncomputable def evaluate (A : Matrix X X Bit) (u : I → X) (x : X) :
    (X → Bit) →ₗ[Bit] Bit where
  toFun z := z x - ∑ i, left A u x i * z (u i)
  map_add' z w := by simp [mul_add,sum_add_distrib]; ring
  map_smul' c z := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,mul_sum]
    congr 1
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem evaluate_eq (A : Matrix X X Bit) (u : I → X) (x y : X) :
    evaluate A u x (fun a => A a y) = after A u x y :=
  (after_apply A u x y).symm

theorem same {x y : X} (e : ∀ i, A i x = A i y) (z : X) :
    after A u z x = after A u z y := by
  rw [← evaluate_eq,← evaluate_eq _ _ _ y]
  exact congrArg (evaluate A u z) (funext e)

theorem reindex (e : I ≃ J) (reg : (A.submatrix u u).det ≠ 0) (same : v ∘ e = u) :
    (A.submatrix v v).det ≠ 0 ∧ after A v = after A u := by
  have hit : (A.submatrix v v).det ≠ 0 := by
    rw [← det_submatrix_equiv_self e,submatrix_submatrix,same]
    exact reg
  refine ⟨hit,?_⟩
  ext x y
  rw [← single hit,← single reg,← det_submatrix_equiv_self (Equiv.sumCongr e (Equiv.refl Unit)),
    submatrix_submatrix]
  have move (z : X) : Sum.elim v (fun _ : Unit => z) ∘ Equiv.sumCongr e (Equiv.refl Unit) =
      Sum.elim u (fun _ : Unit => z) := by
    funext i
    cases i with
    | inl a => exact congrFun same a
    | inr => rfl
  rw [move,move]

omit [DecidableEq J] in
theorem lift {q : J → X} {c : J → Bit} {v : X}
    (eq : ∀ i, A i v = ∑ j, c j * A i (q j)) (z : X) :
    after A u z v = ∑ j, c j * after A u z (q j) := by
  have e : (fun a => A a v) = ∑ j, c j • (fun a => A a (q j)) := by
    funext a
    rw [Finset.sum_apply]
    exact eq a
  rw [← evaluate_eq,e,map_sum]
  simp [evaluate_eq]

end GMP.Panels.Residue

