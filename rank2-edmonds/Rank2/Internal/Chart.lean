import Rank2.Internal.Surface
import Rank2.Internal.Sites

/-! Charts contain only three named sites and the scalar endpoint.
Taking a chart commutes exactly with the shift of a named site. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Surface
open Pencil Transfer

variable {k m : ℕ} {K : Type} [Field K]
    {a : Left m K} {B S : Mid m K} {b : Right m K} {x : K}

def index (σ : Fin k → Fin m) : Ax k → Ax m := Option.map (Bundle.atLine σ)
def part (M : Surface m K) (σ : Fin k → Fin m) : Surface k K :=
  M.submatrix (index σ) (index σ)
def chart (M : Surface m K) (r i j : Fin m) : Surface 3 K :=
  M.part (Bundle.triple r i j)
def interaction (M : Surface m K) (i j : Fin m) := wedge M.mid M.rhs i j
def det (M : Surface m K) (i : Fin m) (x : K) := (1-M.pivot i * Site.probe x).det

theorem interaction_eq (M : Surface m K) (i j : Fin m) :
    M.interaction i j =
      M (vector i 0) none *
        (M (vector i 1) (vector j 0) * M (vector j 0) none +
          M (vector i 1) (vector j 1) * M (vector j 1) none) -
      M (vector i 1) none *
        (M (vector i 0) (vector j 0) * M (vector j 0) none +
          M (vector i 0) (vector j 1) * M (vector j 1) none) := by
  simp only [interaction,wedge,Matrix.mul_apply,Fin.sum_univ_two]
  rfl

omit [Field K] in
theorem part_shape (t : K) (a : Left m K) (B : Mid m K) (b : Right m K)
    (σ : Fin k → Fin m) :
    (shape t a B b).part σ = shape t (Bundle.subL σ a) (Bundle.subB σ B) (Bundle.subR σ b) := by
  ext i j; cases i <;> cases j <;> rfl

theorem part_update (M : Surface m K) (σ : Fin k → Fin m) (i : Fin k) (x : K) :
    (M.part σ).update i x = (M.update (σ i) x).part σ := by
  ext p q
  simp only [update,offset,Matrix.add_apply,Matrix.mul_apply,part,Matrix.submatrix_apply]
  rfl

theorem chart_update (M : Surface m K) (r i j : Fin m) (x : K) :
    (M.chart r i j).update 0 x = (M.update r x).chart r i j :=
  M.part_update (Bundle.triple r i j) 0 x

theorem part_interaction (M : Surface m K) (σ : Fin k → Fin m) (i j : Fin k) :
    (M.part σ).interaction i j = M.interaction (σ i) (σ j) := rfl

theorem chart_forward (M : Surface m K) (r i j : Fin m) :
    (M.chart r i j).interaction 1 2 = M.interaction i j := rfl

theorem chart_backward (M : Surface m K) (r i j : Fin m) :
    (M.chart r i j).interaction 2 1 = M.interaction j i := rfl

theorem chart_det (M : Surface m K) (r i j : Fin m) (x : K) :
    (M.chart r i j).det 0 x = M.det r x := rfl

theorem det_iff (M : Surface m K) (r : Fin m) (x : K) :
    M.det r x ≠ 0 ↔ regular M.mid (scales (Bridge.spike r x)) := by
  rw [Site.regular_iff,regular,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  rfl

theorem det_zero (M : Surface m K) (r : Fin m) : M.det r 0 ≠ 0 := by
  simp [det,Site.probe]

theorem update_zero (M : Surface m K) (r : Fin m) : M.update r 0 = M := by
  simp [update,offset,Site.little,res,Site.probe]

end Rank2.Internal.Surface
