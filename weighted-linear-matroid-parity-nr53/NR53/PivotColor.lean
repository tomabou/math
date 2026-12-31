import NR53.PivotTransfer

/-! A principal pivot is unique and satisfies the one-sided linear equations. The side of exactly the selected coordinates changes, so another rectangular representation suffices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin
open Finset Matrix Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {K N B : Matrix I I F} {X : List I} {side : I → Bool} {i j : I}

theorem Principal.unique (a : Principal X K N) (b : Principal X K B) : N = B := by
  ext i j
  by_cases u : i ∈ X <;> by_cases v : j ∈ X
  · exact congrArg (fun M : Matrix (Chosen X) (Chosen X) F => M ⟨i,u⟩ ⟨j,v⟩)
      (a.top.trans b.top.symm)
  · exact congrArg (fun M : Matrix (Chosen X) (Rest X) F => M ⟨i,u⟩ ⟨j,v⟩)
      (a.right.trans b.right.symm)
  · exact congrArg (fun M : Matrix (Rest X) (Chosen X) F => M ⟨i,u⟩ ⟨j,v⟩)
      (a.left.trans b.left.symm)
  · exact congrArg (fun M : Matrix (Rest X) (Rest X) F => M ⟨i,u⟩ ⟨j,v⟩)
      (a.last.trans b.last.symm)

theorem Equations.principal (u : Equations K N X) (e : Alt K) : Principal X K N :=
  ⟨(Matrix.inv_eq_right_inv u.left).symm,u.right,u.bottom e,u.last e⟩

theorem Principal.equations (a : Principal X K N) (e : Alt K)
    (d : X.Nodup) (r : Regular (corner K X)) : Equations K N X := by
  have v : physical (matrixForm e) = K := by ext i j;exact matrix_at e i j
  have b := equation (A:=matrixForm e) d (criterion d |>.mpr (by rw [v];exact r))
  rw [v] at b
  rwa [a.unique (b.principal e)]

def switched (side : I → Bool) (X : List I) (i : I) :=
  if i ∈ X then !side i else side i

theorem Equations.graded (u : Equations K N X) (e : Alt K) (q : Graded K side Bool.not) :
    Graded N (switched side X) Bool.not := by
  let c := switched side X
  let B := Matrix.of fun i j => if c j = !c i then N i j else 0
  have h : Equations K B X := by
    intro i j
    have m (k) (z : (if k ∈ X then K i k else axis F i k) ≠ 0) : c k = side i := by
      by_cases t : k ∈ X
      · rw [ite_eq_left t] at z
        simp [c,switched,t,q _ _ z]
      · rw [ite_eq_right t] at z
        have p : k = i := by by_contra l; exact z (Pi.single_eq_of_ne l _)
        simp [c,switched,p ▸ t,p]
    have t : ∑ k, (if k ∈ X then K i k else axis F i k)*B k j =
        if c j = !side i then ∑ k, (if k ∈ X then K i k else axis F i k)*N k j else 0 := by
      conv => rhs; arg 3; rw [← show ∑ _k : I, (0:F) = 0 from sum_const_zero]
      rw [← sum_ite_irrel]
      apply sum_congr rfl
      intro k _
      by_cases z : (if k ∈ X then K i k else axis F i k) = 0
      · simp [z]
      · simp [B,m k z,mul_ite]
    rw [t,u i j]
    split
    · rfl
    next w =>
      symm
      by_contra y
      apply w
      by_cases r : j ∈ X
      · rw [ite_eq_left r] at y
        have p : j = i := by by_contra l; exact y (Pi.single_eq_of_ne l _)
        simp [c,switched,p,p ▸ r]
      · rw [ite_eq_right r] at y
        simp [c,switched,r,q i j y]
  have r := (u.principal e).unique (h.principal e)
  intro i j n
  by_contra y
  apply n
  exact (congrArg (fun M : Matrix I I F => M i j) r).trans (ite_eq_right y)

end NR53.Wedge.Spin
