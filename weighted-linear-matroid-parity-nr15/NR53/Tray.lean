import NR53.Rack
import NR53.OrdinaryComplete

/-! Build the ordinary matrix from one token per external axis.
The token records either a coordinate in the rectangular physical
array or an index of a forced unit contact. -/
set_option autoImplicit false
namespace NR53.Rack
open Matrix Finset Module Ordinary Skew
variable {F : Type} [Field F] {r p k : ℕ}

abbrev Token := Bool × ℕ
abbrev Tray (F : Type) := (ℕ × ℕ × ℕ) × Grid F × Mem Token × Mem Token

def contact (g : Grid F) (i j : Token) :=
  if i.1 then (if j.1 then g i.2 j.2 else 0)
  else if j.1 then 0 else if i.2 = j.2 then 1 else 0

def value (x : Tray F) (i j : ℕ) :=
  if j < 2*x.1.2.2 then (if i = j then 1 else 0)
  else contact x.2.1 (x.2.2.1 i) (x.2.2.2 j)

def program (x : Tray F) : Ordinary.State F :=
  (((x.1.1,x.1.2.1),rectangle x.1.1 (2*x.1.2.1) (value x),fun _ => 0),
    tab false x.1.2.1 (fun j => decide (j < x.1.2.2)),
    tab false x.1.1 (fun i => decide (2*x.1.2.2 ≤ i)))

variable (x : Tray F)

def content : Mat F x.1.1 x.1.2.1 := (program x).1.matrix

theorem read (i : Fin x.1.1) (j : Fin x.1.2.1) (b : Bool) :
    (content x) i (j,b) = value x i.val (2*j.val + leg b) := by
  have h : 2*j.val + leg b < 2*x.1.2.1 := by
    have := j.isLt; cases b <;> simp [leg]; omega
  exact rectangle_in _ i.isLt h

theorem given_mask :
    (program x).1.decode (program x).2.1 = givenPairs x.1.2.1 x.1.2.2 := by
  change univ.filter (fun i : Fin x.1.2.1 => (program x).2.1 i.val) = _
  ext i
  simp [program]

theorem loose_mask :
    singles (program x) = loose x.1.1 x.1.2.2 := by
  change univ.filter (fun i : Fin x.1.1 => (program x).2.2 i.val) = _
  ext i
  simp [program]

variable (z : Sized x.1.1 x.1.2.1 x.1.2.2)

theorem baseline : base (content x) z.arrangement = 1 := by
  apply z.base_one
  intro j h b i
  have e : 2*j.val + leg b < 2*x.1.2.2 := by cases b <;> simp [leg] <;> omega
  rw [read,value,ite_eq_left e]

include z in
theorem valid : Valid (program x) := by
  rw [Valid,given_mask,loose_mask]
  exact z.completed (baseline x z)

theorem rect (l : LocalAxes (givenPairs x.1.2.1 x.1.2.2) (loose x.1.1 x.1.2.2))
    {i : Fin x.1.2.1} (q : i ∉ givenPairs x.1.2.1 x.1.2.2) (b : Bool) :
    chart (content x) z.arrangement (z.arrangement l) (i,b) =
      contact x.2.1 (x.2.2.1 (z.arrangement l).val) (x.2.2.2 (2*i.val + leg b)) := by
  have y : ¬ 2*i.val + leg b < 2*x.1.2.2 := by rw [given] at q; omega
  rw [chart,baseline,inv_one,Matrix.one_mul,read,value,ite_eq_right y]

end NR53.Rack
