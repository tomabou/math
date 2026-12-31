import Rank2.Internal.Site
import Rank2.Internal.Duel

/-! One square array contains the running value, row, feedback matrix
and column. Each update adds a product of width two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Pencil Transfer
open scoped Matrix

abbrev Ax (m : ℕ) := Option (Line m)
abbrev Surface (m : ℕ) (K : Type) := Matrix (Ax m) (Ax m) K

namespace Surface

variable {m : ℕ} {K : Type} [Field K] {r : Fin m} {x : K}
    {B S W : Mid m K} {a : Left m K} {b : Right m K} {t : K}

def shape (t : K) (a : Left m K) (B : Mid m K) (b : Right m K) : Surface m K :=
  Matrix.of fun i j =>
    match i,j with
    | none,none => t
    | none,some q => a () q
    | some p,none => b p ()
    | some p,some q => B p q

def point (a : Left m K) (B S : Mid m K) (b : Right m K) : Surface m K :=
  shape ((a*S*b) () ()) (moveL B S a) (advance B S) (moveR B S b)

def vector (r : Fin m) (p : Fin 2) : Ax m := some (r,p)
def lhs (M : Surface m K) : Left m K := M.submatrix (fun _ => none) some
def mid (M : Surface m K) : Mid m K := M.submatrix some some
def rhs (M : Surface m K) : Right m K := M.submatrix some (fun _ => none)
def out (M : Surface m K) : K := M none none
def pivot (M : Surface m K) (r : Fin m) : Site.Square K := M.submatrix (vector r) (vector r)
def west (M : Surface m K) (r : Fin m) := M.submatrix id (vector r)
def north (M : Surface m K) (r : Fin m) := M.submatrix (vector r) id

def offset (M : Surface m K) (r : Fin m) (L : Site.Square K) :=
  M + M.west r * L * M.north r
def update (M : Surface m K) (r : Fin m) (x : K) :=
  M.offset r (Site.little (M.pivot r) x)

@[simp] theorem point_zero (a : Left m K) (B : Mid m K) (b : Right m K) :
    point a B 0 b = shape 0 a B b := by
  simp [point,moveL,moveR,advance]

theorem compact (t : K) (a : Left m K) (B : Mid m K) (b : Right m K) (r : Fin m)
    (L : Site.Square K) :
    (shape t a B b).offset r L =
      shape (t+(a*Site.lift r L*b) () ()) (moveL B (Site.lift r L) a)
        (advance B (Site.lift r L)) (moveR B (Site.lift r L) b) := by
  simp only [moveL,moveR,advance,Site.lift,← Matrix.mul_assoc,mul_port,
    Matrix.mul_assoc _ (port _)ᵀ,port_mul]
  ext i j
  cases i <;> cases j <;> rfl

theorem update_eq (h : Resolves B (scales (Bridge.spike r x)) S)
    (t : K) (a : Left m K) (b : Right m K) :
    (shape t a B b).update r x =
      shape (t+(a*S*b) () ()) (moveL B S a) (advance B S) (moveR B S b) := by
  rw [update,compact,Site.solve_eq h]
  rfl

theorem update_point (h : Resolves (advance B S) (scales (Bridge.spike r x)) W)
    (a : Left m K) (b : Right m K) :
    (point a B S b).update r x =
      point a B (S + (W + S*B*W + W*B*S + S*B*W*B*S)) b := by
  rw [point,point,update_eq h,moveL_compose,advance_compose,moveR_compose,move_transfer]
  rfl

theorem update_blocks (M : Surface m K) (r : Fin m) (x : K) (i j : Ax m) :
    M.update r x i j = M i j +
      ((M.west r * Site.little (M.pivot r) x) * M.north r) i j := rfl

end Surface
end Rank2.Internal
