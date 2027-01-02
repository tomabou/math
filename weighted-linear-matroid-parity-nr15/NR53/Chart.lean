import NR53.Exchange
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! U.1.3 and O.3. A chart includes all columns, including the basis itself.
An exchange can be performed in one step using a small inverse and two
rectangular products. The calculation is valid in any characteristic. -/
set_option autoImplicit false
noncomputable section
namespace NR53
open Matrix Finset
variable {F I E K : Type} [Field F] [Fintype I] [DecidableEq I]

structure Chart (A : Matrix I E F) (B : I → E) (C : Matrix I E F) : Prop where
  regular : IsUnit (A.submatrix id B)
  represents : A.submatrix id B * C = A

namespace Chart
variable {A C : Matrix I E F} {B B' : I → E}

theorem eq_inv (h : Chart A B C) : C = (A.submatrix id B)⁻¹ * A := by
  calc
    C = (A.submatrix id B)⁻¹ * (A.submatrix id B * C) := by
      rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp h.regular),Matrix.one_mul]
    _ = _ := by rw [h.represents]

theorem pick (h : Chart A B C) (e : K → E) :
    (A.submatrix id B) * C.submatrix id e = A.submatrix id e := by
  have eq := congrArg (fun X : Matrix I E F => X.submatrix id e) h.represents
  simpa only [Matrix.submatrix_mul _ _ id id e Function.bijective_id,
    Matrix.submatrix_id_id] using eq

theorem identity (h : Chart A B C) : C.submatrix id B = 1 := by
  rw [h.eq_inv,Matrix.submatrix_mul _ _ id id B Function.bijective_id,
    submatrix_id_id,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.regular)]

variable [Fintype K] [DecidableEq K]

def Changed (B B' : I → E) (l : K → I) (e : K → E) : Prop :=
  (∀ k, B' (l k) = e k) ∧ (∀ i, i ∉ Set.range l → B' i = B i)

def rows (F : Type) [Field F] (l : K → I) : Matrix K I F :=
  (1 : Matrix I I F).submatrix l id

def delta (C : Matrix I E F) (l : K → I) (e : K → E) : Matrix I K F :=
  C.submatrix id e - (1 : Matrix I I F).submatrix id l

def change (C : Matrix I E F) (l : K → I) (e : K → E) : Matrix I I F :=
  1 + delta C l e * rows F l

def refresh (C : Matrix I E F) (l : K → I) (e : K → E) : Matrix I E F :=
  C - delta C l e * ((C.submatrix l e)⁻¹ * C.submatrix l id)

omit [Fintype K] [DecidableEq K] in
theorem rows_mul (l : K → I) (X : Matrix I E F) :
    rows F l * X = X.submatrix l id := by
  ext k i
  simp [rows,Matrix.mul_apply,Matrix.one_apply]

omit [Fintype K] in
theorem core (C : Matrix I E F) {l : K → I} (hl : Function.Injective l) (e : K → E) :
    1 + rows F l * delta C l e = C.submatrix l e := by
  rw [delta,Matrix.mul_sub,rows_mul,rows_mul]
  change 1 + (C.submatrix l e - (1 : Matrix I I F).submatrix l l) = _
  rw [submatrix_one l hl,add_sub_cancel]

theorem change_regular (C : Matrix I E F) {l : K → I} (hl : Function.Injective l) (e : K → E) :
    IsUnit (change C l e) ↔ IsUnit (C.submatrix l e) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.isUnit_iff_isUnit_det,change,
    Matrix.det_one_add_mul_comm,core C hl e]

theorem columns (h : Chart A B C) {l : K → I} (hl : Function.Injective l) {e : K → E}
    (hb : Changed B B' l e) : C.submatrix id B' = change C l e := by
  ext i j
  by_cases hmem : j ∈ Set.range l
  · obtain ⟨k,rfl⟩ := hmem
    simp only [change,Matrix.add_apply,Matrix.mul_apply,rows,submatrix_apply,id_eq,
      Matrix.one_apply,hl.eq_iff,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    simp [delta,hb.1,Matrix.one_apply]
  · have hne : ∀ k, l k ≠ j := fun k hk => hmem ⟨k,hk⟩
    have hx := congrFun (congrFun (congrArg Matrix.of.symm h.identity) i) j
    change C i (B j) = (1 : Matrix I I F) i j at hx
    simp [change,Matrix.mul_apply,rows,Matrix.one_apply,hne,hb.2 j hmem,hx]

theorem exchange_iff (h : Chart A B C) {l : K → I} (hl : Function.Injective l) {e : K → E}
    (hb : Changed B B' l e) : IsUnit (A.submatrix id B') ↔ IsUnit (C.submatrix l e) := by
  rw [← h.pick B',h.columns hl hb,IsUnit.mul_iff,change_regular C hl e,and_iff_right h.regular]

theorem action (C : Matrix I E F) {l : K → I} (hl : Function.Injective l) {e : K → E}
    (he : IsUnit (C.submatrix l e)) : change C l e * refresh C l e = C := by
  have eq : change C l e * delta C l e = delta C l e * C.submatrix l e := by
    rw [change,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc]
    conv => rhs; rw [← core C hl e,Matrix.mul_add,Matrix.mul_one]
  rw [refresh,Matrix.mul_sub,← Matrix.mul_assoc _ (delta C l e),eq,
    Matrix.mul_assoc _ (C.submatrix l e),← Matrix.mul_assoc (C.submatrix l e),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp he),Matrix.one_mul,
    change,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,rows_mul,add_sub_cancel_right]

theorem exchange (h : Chart A B C) {l : K → I} (hl : Function.Injective l) {e : K → E}
    (hb : Changed B B' l e) (he : IsUnit (C.submatrix l e)) :
    Chart A B' (refresh C l e) := by
  refine ⟨(h.exchange_iff hl hb).mpr he,?_⟩
  rw [← h.pick B',h.columns hl hb,Matrix.mul_assoc,action C hl he,h.represents]

end Chart
end NR53
