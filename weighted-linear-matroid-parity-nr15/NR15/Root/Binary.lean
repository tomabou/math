import NR15.Root.Half
import NR15.Root.Color

/-! A balanced binary grading of any regular restriction. The selected
pairs are allowed to have endpoints of different colors, in particular
an auxiliary socket and its next arm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Binary
open NR53 NR53.Skew Matrix Finset
variable {F I J K : Type} [Field F] [Fintype I] [Fintype J]
  {M : Matrix (I ⊕ J) (I ⊕ J) F} {D : Matrix I J F}

theorem card (h : Half.Inject D) : Fintype.card J ≤ Fintype.card I := by
  have inj : Function.Injective D.mulVecLin := by
    intro x y e
    apply sub_eq_zero.mp
    exact h _ (by rw [mulVec_sub,show D *ᵥ x = D *ᵥ y from e,sub_self])
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

theorem balanced (h : Regular M)
    (p : ∀ i j, M (.inl i) (.inl j) = 0)
    (q : ∀ i j, M (.inr i) (.inr j) = 0) :
    Fintype.card I = Fintype.card J ∧ Half.Inject (M.submatrix Sum.inl Sum.inr) ∧
      Half.Inject (M.submatrix Sum.inr Sum.inl) := by
  have a : Half.Inject (M.submatrix Sum.inl Sum.inr) := by
    intro y e
    let z := Sum.elim (fun _ : I => 0) y
    have kill : M *ᵥ z = 0 := by
      ext (i|i)
      · simpa [mulVec,dotProduct,Fintype.sum_sum_type,z] using congrFun e i
      · simp [mulVec,dotProduct,Fintype.sum_sum_type,z,q]
    exact funext fun j => congrFun (h _ kill) (.inr j)
  have b : Half.Inject (M.submatrix Sum.inr Sum.inl) := by
    intro x e
    let z := Sum.elim x (fun _ : J => 0)
    have kill : M *ᵥ z = 0 := by
      ext (i|i)
      · simp [mulVec,dotProduct,Fintype.sum_sum_type,z,p]
      · simpa [mulVec,dotProduct,Fintype.sum_sum_type,z] using congrFun e i
    exact funext fun j => congrFun (h _ kill) (.inl j)
  exact ⟨le_antisymm (card b) (card a),a,b⟩

theorem both (p : ∀ i j, M (.inl i) (.inl j) = 0)
    (q : ∀ i j, M (.inr i) (.inr j) = 0)
    (a : Half.Inject (M.submatrix Sum.inl Sum.inr))
    (b : Half.Inject (M.submatrix Sum.inr Sum.inl)) : Regular M := by
  intro z e
  have x : z ∘ Sum.inl = (0:I → F) := by
    apply b
    ext i
    simpa [mulVec,dotProduct,Fintype.sum_sum_type,q] using congrFun e (.inr i)
  have y : z ∘ Sum.inr = (0:J → F) := by
    apply a
    ext i
    simpa [mulVec,dotProduct,Fintype.sum_sum_type,p] using congrFun e (.inl i)
  exact funext fun i => Sum.rec (fun i => congrFun x i) (fun j => congrFun y j) i

def silent [DecidableEq K] (M : Matrix I I F) (f : I → K) : Matrix I I F :=
  Matrix.of fun i j => if f i = f j then M i j else 0

theorem masked [DecidableEq K] [DecidableEq I] {A : Matrix (I ⊕ I) (I ⊕ I) F}
    (alt : Alt A) (p : ∀ i j, A (.inl i) (.inl j) = 0)
    (q : ∀ i j, A (.inr i) (.inr j) = 0)
    {f : I ⊕ I → K} (d : (Blocks.mask (A.submatrix Sum.inl Sum.inr) f).det ≠ 0) :
    Regular (silent A f) := by
  let B := Blocks.mask (A.submatrix Sum.inl Sum.inr) f
  have h : Regular B := regular_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr d))
  have g : (silent A f).submatrix Sum.inr Sum.inl = -Bᵀ := by
    ext i j
    simp only [silent,B,Blocks.mask,submatrix_apply,of_apply,Matrix.neg_apply,Matrix.transpose_apply]
    rw [alt.entry]
    by_cases eq : f (.inr i) = f (.inl j)
    · rw [ite_eq_left eq,ite_eq_left eq.symm]
    rw [ite_eq_right eq,ite_eq_right (Ne.symm eq),neg_zero]
  apply both (M := silent A f) (fun i j => by simp [silent,p]) (fun i j => by simp [silent,q]) h
  rw [g]
  simp only [Half.Inject,neg_mulVec,neg_eq_zero]
  exact Half.flip (B := B) rfl h

theorem regular_fiber [DecidableEq K] [DecidableEq I] {A : Matrix I I F}
    {f : I → K} (h : Regular (silent A f)) (k : K) :
    Schur.Nonsingular A (Blocks.fiber f k) := by
  intro x on z
  apply h
  ext i
  by_cases eq : f i = k
  · refine Eq.trans ?_ (z i (Blocks.in_fiber.mpr eq))
    apply sum_congr rfl
    intro j _
    by_cases e : f j = k
    · simp [silent,eq,e]
    simp [on j (fun y => e (Blocks.in_fiber.mp y))]
  · apply sum_eq_zero
    intro j _
    by_cases e : f j = k
    · simp [silent,e,eq]
    simp [on j (fun y => e (Blocks.in_fiber.mp y))]

end NR15.Root.Binary
