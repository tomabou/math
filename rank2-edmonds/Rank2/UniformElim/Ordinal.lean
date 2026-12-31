import Rank2.UniformElim.Definition

/-! The sum decomposition is used only in the correctness proof. Data
and programs always use the concatenated consecutive indices. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission Matrix

variable {h w r n N b : ℕ} {K : Type} [Field K]

theorem reindex {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
    {M : Matrix I J K} {P : Matrix J I K} (e : U ≃ I) (hp : Elim.Pivot M r P) :
    Elim.Pivot (M.submatrix e id) r (P.submatrix id e) := by
  obtain ⟨f,q,hf⟩ := hp
  let a := f.trans e.symm.toEmbedding
  have hm : M.submatrix e id * P.submatrix id e = (M*P).submatrix e e :=
    Matrix.submatrix_mul_equiv M P e (Equiv.refl J) e
  refine ⟨a,q,?_,?_,?_,?_⟩
  · exact fun j hj i => hf.offRow j hj (e i)
  · intro i hi j
    apply hf.offCol (e i) _ j
    rintro ⟨z,hz⟩
    apply hi
    exact ⟨z,show e.symm (f z) = i by rw [hz, Equiv.symm_apply_apply]⟩
  · rw [hm]
    ext u v
    change (M*P) (e (e.symm (f u))) (e (e.symm (f v))) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg (fun A : Matrix (Fin r) (Fin r) K => A u v) hf.onRows
  · rw [hm, Matrix.submatrix_mul_equiv, hf.exact]

def halves (M : Matrix (Fin (h+h)) (Fin w) K) :
    Matrix (Fin h ⊕ Fin h) (Fin w) K :=
  M.submatrix finSumFinEquiv id

def append (P : Matrix (Fin w) (Fin h ⊕ Fin h) K) :
    Matrix (Fin w) (Fin (h+h)) K :=
  P.submatrix id finSumFinEquiv.symm

theorem rejoin {M : Matrix (Fin (h+h)) (Fin w) K}
    {P : Matrix (Fin w) (Fin h ⊕ Fin h) K} (hp : Elim.Pivot (halves M) r P) :
    Elim.Pivot M r (append P) := by
  have h := reindex finSumFinEquiv.symm hp
  have he : (halves M).submatrix finSumFinEquiv.symm id = M := by
    ext i j
    simp only [halves, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq]
  rw [he] at h
  exact h

theorem halves_origin {M : Matrix (Fin (h+h)) (Fin w) K} {g : Gauge K}
    (hm : Elim.Origin g N b M) : Elim.Origin g N b (halves M) :=
  hm.submatrix _ _ (by simp) le_rfl

end Rank2.UniformElim
