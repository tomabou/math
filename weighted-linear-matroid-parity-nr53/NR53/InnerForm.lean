import NR53.NormalizeRow
import NR53.LocalExposure
import NR53.UndoPrice

/-! The coordinate changes on the new parts form a single linear
map with a square-zero off-diagonal term. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge
namespace Guide
variable (g : Guide E)

def forward : (I → F) →ₗ[F] (I → F) :=
  Matrix.toLin' (Matrix.of fun i j =>
    (axis F j + g.coeff j • axis F (g.stage.pin j)) i)

theorem entry (i : I) :
    g.forward (axis F i) = axis F i + g.coeff i • axis F (g.stage.pin i) := by
  ext j
  rw [forward,Matrix.toLin'_apply]
  exact dot_axis _ _

theorem center (i : I) : g.coeff (g.stage.pin i) = 0 := by
  rw [coeff,ite_eq_right]
  rintro ⟨f,h⟩
  have v := g.stage.fixed i
  change (if E.full _ then _ else _) = _ at v
  exact h (ite_eq_left f |>.symm.trans v).symm

theorem coeff_pin (i : I) :
    g.vec i = axis F i - g.coeff i • axis F (g.stage.pin i) := by
  by_cases h : E.full (R.ofAxis i)
  · simp [stage,who,h,vec]
  · simp [vec,coeff,h]

theorem undo (i : I) :
    g.vec i + g.coeff i • g.vec (g.stage.pin i) = axis F i := by
  rw [g.coeff_pin i,g.coeff_pin (g.stage.pin i),g.center,zero_smul,sub_zero,sub_add_cancel]

theorem dual (z : I → F) :
    (dotProductEquiv F I (g.pullRow z)).comp g.forward = dotProductEquiv F I z := by
  apply (Pi.basisFun F I).ext
  intro i
  rw [Pi.basisFun_apply]
  change g.pullRow z ⬝ᵥ g.forward (axis F i) = z ⬝ᵥ axis F i
  rw [g.entry,dotProduct_add,dotProduct_smul,dot_axis,dot_axis]
  rw [pullRow,pullRow,← dotProduct_smul,← dotProduct_add,g.undo,dot_axis]

theorem pull_ne {z : I → F} (h : z ≠ 0) : g.pullRow z ≠ 0 := by
  intro q
  apply h
  apply (dotProductEquiv F I).injective
  rw [← g.dual z,q,map_zero]
  rfl

theorem local_entry (e : E.together k (R.ofAxis i)) (h : E.full k) :
    g.forward (axis F i) = rebase (g.pin k) (g.normLine k) (axis F i) := by
  have f := (E.same e).mp h
  have a : g.point i = g.pin k := (g.group.mpr e).symm
  have u : g.stage.pin i = g.pin k := (ite_eq_left f).trans a
  rw [g.entry,u,rebase_axis]
  by_cases v : i = g.pin k
  · rw [coeff,ite_eq_right (by rw [a]; tauto),offset,v,g.at_norm h]
    simp [axis]
  · simp [coeff,f,a,v,offset,normLine,← E.agree e,axis,Ne.symm v,div_eq_mul_inv,mul_comm]

/-! Split the old contact form into all contacts inside a new
part, and the pullback of the contacts between the new parts. -/
def internal (B : Matrix I I F) : Matrix I I F :=
  Matrix.of fun i j => if g.stage.pin i = g.stage.pin j then B i j else 0

theorem internal_alt (h : Alt B) : Alt (g.internal B) := by
  apply alt_of_entries
  · intro i; simp [internal,h.diagonal]
  · intro i j
    by_cases a : g.stage.pin i = g.stage.pin j
    · simp [internal,a,h.entry i j]
    · simp [internal,a,Ne.symm a]

theorem outer (h : Alt B) (i j : I) :
    ((matrixForm (g.outside_alt h)).pull g.forward).val (axis F i) (axis F j) =
      if g.stage.pin i = g.stage.pin j then 0 else B i j := by
  change (matrixForm (g.outside_alt h)).val (g.forward (axis F i)) (g.forward (axis F j)) = _
  have e (a b : I) :
      (matrixForm (g.outside_alt h)).val (axis F a) (axis F b) =
        if g.stage.pin a = g.stage.pin b then 0
        else (matrixForm h).val (g.vec a) (g.vec b) := by
    simp only [matrix_at,outside,of_apply,g.joined]
    split_ifs <;> first | rfl | tauto
  rw [g.entry,g.entry]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,e,g.stage.fixed]
  split
  · simp
  · rw [← matrix_at h i j,← g.undo i,← g.undo j]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]

theorem global_test (h : Alt B) (c z : I → F) {x : Ext F (I → F)}
    (a : OnAxes Set.univ x) :
    tested (matrixForm (g.outside_alt h)) (g.pullRow c) (g.pullRow z)
      (Wedge.push g.forward ((matrixForm (g.internal_alt h)).C x)) =
      tested (matrixForm h) c z x := by
  have e : ((matrixForm (g.internal_alt h)).plus
      ((matrixForm (g.outside_alt h)).pull g.forward)).C x = (matrixForm h).C x := by
    apply a.form_eq
    intro i _ j _
    rw [Form.plus,LinearMap.add_apply,LinearMap.add_apply,g.outer h,matrix_at,matrix_at,
      internal,of_apply]
    split <;> simp
  rw [tested_eq,tested_eq,Form.natural,← Form.combine,e,cut_push,cut_push,g.dual,g.dual,vac_push]

end Guide

end NR53.Skew.Hubs
