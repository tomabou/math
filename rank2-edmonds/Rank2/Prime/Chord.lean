import Rank2.Prime.Turn
import Rank2.Internal.NajiGeometry

/-! The cell table of a double-occurrence word, allowing an arbitrary scalar diagonal. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Chord
open scoped Classical
variable {m : ℕ} {K : Type} [Field K] {w : Fin m × Bool → ℕ}
    {E : Fin m → Fin m → Prop} {r d x v y : Fin m → K} {c : K}
    {i j k l : Fin m} {W : Cells m K}

def left (w : Fin m × Bool → ℕ) (i : Fin m) := w (i,true)
def right (w : Fin m × Bool → ℕ) (i : Fin m) := w (i,false)

def earlier (K : Type) [Field K] (a b : ℕ) : K := if a < b then 1 else 0
def late (K : Type) [Field K] (w : Fin m × Bool → ℕ) (i : Fin m) (n : ℕ) :=
  earlier K (right w i) n
def arc (K : Type) [Field K] (w : Fin m × Bool → ℕ) (i : Fin m) (n : ℕ) :=
  earlier K (left w i) n - late K w i n

def table (w : Fin m × Bool → ℕ) (r d : Fin m → K) (c : K) : Cells m K := fun i j =>
  if i = j then cell (d i) 0 0 (d i) else
    cell (r j * (arc K w j (left w i) - 1))
      (c * late K w j (left w i))
      ((r i * r j / c) * (arc K w j (left w i) - arc K w j (right w i)))
      (r i * (late K w j (left w i) - late K w j (right w i)))

theorem diag (w : Fin m × Bool → ℕ) (r d : Fin m → K) (c : K) (i : Fin m) :
    table w r d c i i = cell (d i) 0 0 (d i) := by rw [table,ite_eq_left rfl]

theorem p (h : i ≠ j) :
    P (table w r d c) i j = r j * (arc K w j (left w i) - 1) := by
  rw [P,table,ite_eq_right h]; rfl

theorem q (h : i ≠ j) :
    Q (table w r d c) i j = c * late K w j (left w i) := by
  rw [Q,table,ite_eq_right h]; rfl

theorem bottom (h : i ≠ j) :
    H (table w r d c) i j =
      (r i * r j / c) * (arc K w j (left w i) - arc K w j (right w i)) := by
  rw [H,table,ite_eq_right h]; rfl

theorem last (h : i ≠ j) :
    R (table w r d c) i j =
      r i * (late K w j (left w i) - late K w j (right w i)) := by
  rw [R,table,ite_eq_right h]; rfl

def labels (w : Fin m × Bool → ℕ) := Naji.labels (left w) (right w)

theorem valid (hw : Naji.Word E w) : Naji.Eqns E (labels w) 1 :=
  hw.diagram.valid

theorem ordered (hw : Naji.Word E w) (i : Fin m) : left w i < right w i := hw.order i

end Chord

end Rank2.Prime
