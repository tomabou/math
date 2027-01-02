import NR15.Tier.ZfGrid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair Matrix Finset NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k j l b r : ℕ} [NeZero n]
  {i s : Fin n} {v : F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ}


variable {C D : Matrix (Fin n) (Fin n) F} {w y : Fin n → F} {mode : Bool}

def restrictor (n r : ℕ) (F : Type) [Field F] : Matrix (Fin n) (Fin n) F :=
  diagonal fun i => if i.val < r then 1 else 0

structure Lifted (r : ℕ) (A B : Matrix (Fin n) (Fin n) F) : Prop where
  left : A * restrictor n r F = restrictor n r F * B
  right : restrictor n r F * A = B * restrictor n r F

theorem Lifted.mul (p : Lifted r A B) (q : Lifted r C D) : Lifted r (A*C) (B*D) := by
  constructor
  · rw [Matrix.mul_assoc,q.left,← Matrix.mul_assoc,p.left,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,p.right,Matrix.mul_assoc,q.right,Matrix.mul_assoc]

theorem Lifted.skip : Lifted r (1 : Matrix (Fin n) (Fin n) F) 1 :=
  ⟨by simp,by simp⟩

theorem lift_shear (s : Fin n) (h : ∀ i, w i ≠ 0 → (i.val < r ↔ s.val < r)) :
    Lifted r (changeAt s w) (if s.val < r then changeAt s w else 1) := by
  by_cases a : s.val < r
  · rw [ite_eq_left a]
    suffices b : changeAt s w * restrictor n r F = restrictor n r F * changeAt s w from ⟨b,b.symm⟩
    rw [changeAt,Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one]
    congr 1
    ext i j
    rw [restrictor,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.vecMulVec_apply]
    by_cases c : j = s
    · subst j
      by_cases e : w i = 0
      · simp [e]
      simp [a,(h _ e).mpr a]
    simp [Pi.single_eq_of_ne c]
  rw [ite_eq_right a,changeAt]
  constructor
  · rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_one]
    refine add_eq_left.mpr ?_
    ext i j
    rw [restrictor,Matrix.mul_diagonal,Matrix.vecMulVec_apply]
    by_cases c : j = s
    · subst j;simp [a]
    simp [Pi.single_eq_of_ne c]
  rw [Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
  refine add_eq_left.mpr ?_
  ext i j
  rw [restrictor,Matrix.diagonal_mul,Matrix.vecMulVec_apply]
  by_cases e : w i = 0
  · simp [e]
  simp [(h _ e).not.mpr a]

theorem Lifted.apply (p : Lifted r A B) (h : Acts mode B x y) :
    Acts mode A (restrictor n r F *ᵥ x) (restrictor n r F *ᵥ y) := by
  cases mode <;> simp only [Acts,ite_true,Bool.false_eq_true,ite_false] at *
  · have u := congrArg Matrix.transpose p.right
    rw [Matrix.transpose_mul,Matrix.transpose_mul,show (restrictor n r F)ᵀ = restrictor n r F by
      simp [restrictor]] at u
    rw [Matrix.mulVec_mulVec,u,← Matrix.mulVec_mulVec,h]
  rw [Matrix.mulVec_mulVec,p.left,← Matrix.mulVec_mulVec,h]

end NR15.Log
