import Rank2.Internal.Web
import Rank2.Internal.Level

/-! The width-three pivot in normalized coordinates. The two-sided
test stores the reverse data transposed in the second factor. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open scoped Matrix

abbrev Mat3 (K : Type) := Matrix (Fin 3) (Fin 3) K
abbrev Gates (K : Type) := Mat3 K × Mat3 K

variable {K : Type} [Field K] {m : ℕ}
    {M N R V : Mat2 K} {W : Cells m K} {i z u w : Fin m}

def border (M : Mat2 K) : Mat3 K :=
  !![M 0 0,M 0 1,1;M 1 0,M 1 1,0;0,1,0]

def undo (M : Mat2 K) : Mat3 K :=
  let p := M 0 0
  let q := M 0 1
  let e := (M 1 0)⁻¹
  let k := M 1 1
  !![0,e,-k*e;0,0,1;1,-p*e,p*k*e-q]

theorem border_undo (h : M 1 0 ≠ 0) : border M * undo M = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [border,undo,Matrix.mul_apply,Fin.sum_univ_three,h] <;>
    field_simp <;> ring

theorem undo_border (h : M 1 0 ≠ 0) : undo M * border M = 1 :=
  mul_eq_one_comm.mp (border_undo h)

def form (R M N : Mat2 K) : Mat2 K :=
  let t := (M 1 0)⁻¹
  let p := R 0 0 - M 0 0
  let k := N 1 1 - M 1 1
  !![N 0 0 + p*N 1 0*t,N 0 1 + R 0 1 - M 0 1 + p*k*t;
     R 1 0 * N 1 0*t,R 1 1 + R 1 0*k*t]

theorem border_product (R M N : Mat2 K) :
    border R * undo M * border N = border (form R M N) := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [border,undo,form,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem border_inj : Function.Injective (border (K := K)) := by
  intro M N h
  ext p q
  fin_cases p <;> fin_cases q
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 0) 1
  · exact congrFun (congrFun h 1) 0
  · exact congrFun (congrFun h 1) 1

def forward (W : Cells m K) (i j : Fin m) := (border (W i j),(border (W j i))ᵀ)
def backward (W : Cells m K) (i j : Fin m) := (undo (W i j),(undo (W j i))ᵀ)

def FitsCells (W : Cells m K) (i z u w : Fin m) :=
  forward W u w = forward W u z * backward W i z * forward W i w

theorem fits_cells :
    FitsCells W i z u w ↔
      W u w = form (W u z) (W i z) (W i w) ∧ W w u = form (W w i) (W z i) (W z u) := by
  change (border (W u w),(border (W w u))ᵀ) =
    (border (W u z) * undo (W i z) * border (W i w),
      (border (W z u))ᵀ * (undo (W z i))ᵀ * (border (W w i))ᵀ) ↔ _
  rw [Prod.mk.injEq,border_product,← Matrix.transpose_mul,← Matrix.transpose_mul,
    ← Matrix.mul_assoc,border_product,Matrix.transpose_inj,border_inj.eq_iff,border_inj.eq_iff]

theorem fits_edges (h : FitsCells W i z u w) (he : W i z 1 0 ≠ 0) :
    W u w 1 0 ≠ 0 ↔ W u z 1 0 ≠ 0 ∧ W i w 1 0 ≠ 0 := by
  rw [(fits_cells.mp h).1]
  simp [form,he]

structure Alternates (W : Cells m K) : Prop where
  diag : ∀ i, W i i 1 0 = 0
  flip : ∀ i j, W j i 1 0 = - W i j 1 0

def web (W : Cells m K) (h : Alternates W) : Web (Fin m) (Gates K) where
  edge i j := W i j 1 0 ≠ 0
  symm := by
    intro i j hi
    rw [h.flip i j]
    exact neg_ne_zero.mpr hi
  irref i := not_not.mpr (h.diag i)
  link := forward W
  back := backward W
  left := by
    intro i z he
    have he' : W z i 1 0 ≠ 0 := by rw [h.flip i z]; exact neg_ne_zero.mpr he
    apply Prod.ext
    · exact undo_border he
    · change (undo (W z i))ᵀ * (border (W z i))ᵀ = 1
      rw [← Matrix.transpose_mul,border_undo he',Matrix.transpose_one]
  right := by
    intro i z he
    have he' : W z i 1 0 ≠ 0 := by rw [h.flip i z]; exact neg_ne_zero.mpr he
    apply Prod.ext
    · exact border_undo he
    · change (border (W z i))ᵀ * (undo (W z i))ᵀ = 1
      rw [← Matrix.transpose_mul,undo_border he',Matrix.transpose_one]
  flip := fun _ h => fits_cells.mpr (fits_cells.mp h).symm
  rectangle := fun he h => fits_edges h he

theorem alternates {a : Left m K} {C : Mid m K} {b : Right m K}
    (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m)) :
    Alternates (Rect.normal a C b) :=
  ⟨fun _ => (hl.framed ha).diag hl rfl,fun _ _ => (hl.framed ha).skew hl rfl rfl⟩

end Rank2.Internal.Cut

