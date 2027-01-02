import NR15.Tier.StudyProject

/-! The columns of a basic pair participate contragrediently
in the ordinary chart. In particular the sign convention for a
fundamental pivot does not change the inverse transpose here. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew Chart Matrix Finset Classical
variable {F : Type} [Field F] {r p h : ℕ}
  {Y : Mat F (r+h+h) (p+h)} {J : Selection p} {C B : Chart.Form F p}
  {U : Change F p} {M : Cell F} {d : Marks F}

def dualCell (M : Cell F) := inverse (Chart.transpose M)

theorem dual_nz (g : det2 M ≠ 0) : det2 (dualCell M) ≠ 0 := by
  have h : det2 (Chart.transpose M) ≠ 0 := by rwa [det2_transpose]
  rw [dualCell,det2_inverse h]
  exact inv_ne_zero h

theorem dual_dual (g : det2 M ≠ 0) : dualCell (dualCell M) = M := by
  have h : Chart.transpose (inverse (Chart.transpose M)) = inverse M := by
    rw [inv_transpose]; rfl
  rw [dualCell,dualCell,h,inverse,det2_inverse g]
  ext <;> simp [inverse,g]

theorem determinant (q : Shows d U) (i : Fin p) : det2 (d i.val) ≠ 0 := by
  obtain ⟨x,a⟩ := U.vec.surjective (axis F (i,false))
  obtain ⟨y,b⟩ := U.vec.surjective (axis F (i,true))
  rw [← q] at a b
  show (d i.val).1 * (d i.val).2.2.2 - (d i.val).2.1 * (d i.val).2.2.1 ≠ 0
  have e := congrFun a (i,false)
  have f := congrFun a (i,true)
  have g := congrFun b (i,false)
  have h := congrFun b (i,true)
  simp [applyMarks,run,axis] at e f g h
  have t : det2 (d i.val) * (x (i,false)*y (i,true) - x (i,true)*y (i,false)) = 1 := by
    calc
      _ = ((d i.val).1*x (i,false)+(d i.val).2.1*x (i,true)) *
          ((d i.val).2.2.1*y (i,false)+(d i.val).2.2.2*y (i,true)) -
          ((d i.val).1*y (i,false)+(d i.val).2.1*y (i,true)) *
          ((d i.val).2.2.1*x (i,false)+(d i.val).2.2.2*x (i,true)) := by unfold det2;ring
      _ = _ := by rw [e,f,g,h];ring
  exact left_ne_zero_of_mul (ne_zero_of_eq_one t)

def adjust (J : Selection p) (d : Marks F) (i : Fin p) :=
  if i ∈ J then dualCell (d i.val) else d i.val

theorem adjust_nz (q : Shows d U) (J : Selection p) (i : Fin p) :
    det2 (adjust J d i) ≠ 0 := by
  unfold adjust
  split
  · exact dual_nz (determinant q i)
  exact determinant q i

def change (q : Shows d U) (J : Selection p) : Change F p :=
  axes (adjust_nz q J)

theorem change_vec (q : Shows d U) (x y : Axis p → F) :
    coeff J ((change q J).vec x) ((change q J).cov y) = U.vec (coeff J x y) := by
  rw [← q]
  funext ⟨i,b⟩
  change (if i ∈ J then run (dualCell (adjust J d i)) (y (i,false)) (y (i,true)) b
    else -run (adjust J d i) (x (i,false)) (x (i,true)) b) = _
  by_cases g : i ∈ J
  · simp only [adjust,ite_eq_left g,dual_dual (determinant q i),applyMarks,coeff]
  simp only [adjust,ite_eq_right g,applyMarks,coeff]
  cases b <;> simp [run,add_comm]

end NR15.Tier.Study
