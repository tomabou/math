import BDSearch
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Operator form of a factored pencil
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank
open Matrix
variable {d n : ℕ} {F : Type} [Field F]

abbrev Space (d n : ℕ) (F : Type) := Row d n → F

def driveL (d : ℕ) (x : Point n F) : Module.End F (Space d n F) := toLin' (drive d x)

lemma driveL_at (x : Point n F) (v : Space d n F) (i : Row d n) :
    driveL d x v i = x i.1 * v i := Matrix.mulVec_diagonal _ _ _

@[simp] lemma driveL_zero : driveL d (0 : Point n F) = 0 := by simp [driveL]
lemma driveL_add (x y : Point n F) : driveL d (x+y) = driveL d x + driveL d y := by
  simp only [driveL,drive_add,map_add]
lemma driveL_smul (x : Point n F) (t : F) : driveL d (t • x) = t • driveL d x := by
  simp only [driveL,drive_smul,map_smul]

def act (D : Data d n F) (x : Point n F) : Module.End F (Space d n F) :=
  toLin' (resp D x)

def array (A : Module.End F (Space d n F)) := flatMat (LinearMap.toMatrix' A)

lemma gate_act (A : Module.End F (Space d n F)) (x : Point n F) (v : Space d n F) :
    toLin' (gate (array A) x) v = v - driveL d x (A v) := by
  rw [gate,array,square_flatMat,map_sub,toLin'_one,toLin'_mul,toLin'_toMatrix']
  rfl

lemma act_solve {A : Module.End F (Space d n F)} {x : Point n F} (ok : Reg (array A) x)
    (b : Space d n F) :
    act (array A) x b = driveL d x (b + A (act (array A) x b)) := by
  have eq := LinearMap.congr_fun (congrArg toLin' ok.equation) b
  rw [toLin'_mul, LinearMap.comp_apply, gate_act, sub_eq_iff_eq_add] at eq
  rw [map_add]
  exact eq

lemma act_unique {A : Module.End F (Space d n F)} {x : Point n F} (ok : Reg (array A) x)
    {b v : Space d n F} (eq : v = driveL d x (b + A v)) :
    act (array A) x b = v := by
  have inj : Function.Injective (toLin' (gate (array A) x)) :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr ok.unit)
  apply inj
  rw [act, ← LinearMap.comp_apply, ← toLin'_mul, ok.equation, gate_act]
  rw [map_add] at eq
  exact (sub_eq_iff_eq_add.mpr eq).symm

lemma Fits.linear_entry (a : Space d n F →ₗ[F] F) (b : Space d n F) :
    Fits 1 (fun M : Block d n F => a (toLin' M b)) := by
  have H (M : Block d n F) :
      a (toLin' M b) = ∑ i, a (Pi.single i 1) * ∑ j, M i j * b j :=
    linear_value a _
  simp only [H]
  apply Fits.sum
  intro i _
  apply Fits.scale
  apply Fits.sum
  intro j _
  exact (Fits.entry _ _).rscale _

end BoundedRank
