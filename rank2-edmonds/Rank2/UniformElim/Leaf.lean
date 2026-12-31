import Rank2.UniformElim.Definition

/-! The single-entry test, division and rank update on consecutive indices. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission Elim Run Matrix

variable {n N b H t : ℕ} {K : Type} [Field K]

private def recip (A : Matrix (Fin 1) (Fin 1) K) : Matrix (Fin 1) (Fin 1) K :=
  Matrix.of fun _ _ => 1 / A 0 0

private theorem pivot_recip {A : Matrix (Fin 1) (Fin 1) K} (ha : A 0 0 ≠ 0) :
    Pivot A 1 (recip A) := by
  have he : A * recip A = 1 := by
    ext i j
    have hi := Subsingleton.elim i 0
    have hj := Subsingleton.elim j 0
    subst i j
    simp [Matrix.mul_apply,recip,ha]
  let e := Function.Embedding.refl (Fin 1)
  have h : ∀ i, i ∈ Set.range e := fun i => ⟨i,rfl⟩
  refine ⟨e,e,fun j hj => (hj (h j)).elim,fun i hi => (hi (h i)).elim,?_,?_⟩
  · rw [he]; rfl
  · rw [he,Matrix.one_mul]

theorem leaf_ok : Correct leaf.code 18 N b H := by
  intro K _ _ g A ha
  have hx : Reads g Code.arg A A 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hcell := Code.get_meets 0 0 hx
  let x : Code (Mat (Fin 1) (Fin 1)) Scalar := Code.get .arg 0 0
  have test : Meets ((Code.isZero x).run (height g) A) (decide (A 0 0 = 0)) 5 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu : uBound N b + uBound N b + 2 ≤ peakBound N b H := by
    unfold peakBound sBound
    omega
  obtain ⟨d,hd⟩ := Fits.of_height (show height g (A 0 0) ≤ uBound N b from ha.small _ _)
  simp only [leaf, code_cond, code_isZero, code_get, code_arg, code_pair, code_number,
    code_matrix, code_zero, code_op, code_one]
  by_cases h : A 0 0 = 0
  · have ha₀ : A = 0 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact h
    refine ⟨0,0,?_,by rw [ha₀]; exact pivot_zero⟩
    have h₀ : Meets ((Code.number 0 : Code (Mat (Fin 1) (Fin 1)) Index).run (height g) A)
        0 1 0 := ⟨rfl,le_rfl,le_rfl⟩
    have hz := (Fits.zero g hd.1 hd.2.1).height_le
    have hv : Reads (A := Mat (Fin 1) (Fin 1)) g (Code.matrix fun _ _ => .lit false) A
        (0 : Matrix (Fin 1) (Fin 1) K) 5 (uBound N b+2) := by
      rw [show 5 = Code.matCost 1 1 1 from rfl, gridCost]
      exact Code.matrix_meets (w := 1) (fun _ _ => ⟨rfl,le_rfl,hz⟩)
    have he : Meets ((Code.isZero x).run (height g) A) true 5 0 := by simpa [h] using test
    apply Run.Meets.weaken (w := 5+(1+(1+5))) (h := max 0 (max 0 (uBound N b+2)))
    · apply Code.cond_meets he
      exact Code.pair_meets h₀ hv
    · decide
    · omega
  · refine ⟨1,recip A,?_,pivot_recip h⟩
    have h₁ : Meets ((Code.number 1 : Code (Mat (Fin 1) (Fin 1)) Index).run (height g) A)
        1 1 0 := ⟨rfl,le_rfl,le_rfl⟩
    have hc : Computes g x A (A 0 0) 4 d (uBound N b) :=
      ⟨hcell.weaken le_rfl (Nat.zero_le _),hd⟩
    obtain ⟨e,hdiv⟩ := (Computes.one (A := Mat (Fin 1) (Fin 1)) g A hd.1 hd.2.1).divide hc
    have hv : Reads g (Code.matrix fun _ _ => .divide (.lit true) x) A
        (recip A) 11 (uBound N b+uBound N b+2) := by
      rw [show 11 = Code.matCost 1 1 7 from rfl, gridCost]
      exact Code.matrix_meets (w := 7) fun _ _ => hdiv.1
    have he : Meets ((Code.isZero x).run (height g) A) false 5 0 := by simpa [h] using test
    apply Run.Meets.weaken (w := 5+(1+(1+11)))
      (h := max 0 (max 0 (uBound N b+uBound N b+2)))
    · apply Code.cond_meets he
      exact Code.pair_meets h₁ hv
    · decide
    · omega

end Rank2.UniformElim
