import FastLDMI.MM.GridFast

/-!
# One rectangular product for a time interval

An n by m matrix times an m by p matrix, with m and p at most n.
Split only the long side. Use the same multiplication bank on all
blocks with scale max(1,m,p), including the last zero-padded one.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}

def width (m p : ℕ) := max 1 (max m p)
def blocks (n b : ℕ) := n/b + 1

def quotient (b : ℕ) (i : Fin n) : Fin (blocks n b) :=
  ⟨i.val/b,Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt i.isLt))⟩

def residue (h : 0 < b) (i : Fin n) : Fin b := ⟨i.val%b,Nat.mod_lt _ h⟩

def takeRow (L : Rect K n m) (start : ℕ) (j : Fin m) : K :=
  if h : start < n then L ⟨start,h⟩ j else 0

def slice (L : Rect K n m) (k : ℕ) : Rect K b m :=
  Matrix.of (fun i j => takeRow L (b*k + i.val) j)

/-- Two counter reads, multiply, add and bind once per row. A scalar
cell compares with the dimension, branches and reads the row and cell.
Eagerly reading the default zero and both indices costs three more. -/
def cut (b : ℕ) (L : Rect K n m) (k : ℕ) : Result (Mat K b m) :=
  tabulate (Bound.given b) fun i =>
    let start := b*k + i.val
    let row := tabulate (Bound.given m) fun j =>
      ⟨takeRow L start j,1+1+1+1+1+1+1⟩
    ⟨row.value,1+1+1+1+1+row.cost⟩

def cutTime (b m : ℕ) := loopCost b (5 + loopCost m 7)

theorem cut_eq (b : ℕ) (L : Rect K n m) (k : ℕ) :
    cut b L k = ⟨slice (b:=b) L k,cutTime b m⟩ := by
  unfold cut
  simp only [tabulate_uniform]
  rfl

/-- Read the two handles and the offset, then dispatch the verified bank. -/
def one (d : Bank) (b : ℕ) (L : Rect K n m) (R : Rect K m p) (k : ℕ) :
    Result (Mat K b p) :=
  let u := cut b L k
  let z := d.run b u.value R
  ⟨z.value,1+1+1+u.cost+1+z.cost⟩

def oneTime (d : Bank) (K : Type) [Field K] (b m p : ℕ) :=
  3 + cutTime b m + 1 + d.time K b b p m

theorem one_eq (g : d.Good) (h : 0 < b) (f : m ≤ b) (r : p ≤ b)
    (L : Rect K n m) (R : Rect K m p) (k : ℕ) :
    one d b L R k = ⟨slice (b:=b) L k * R,oneTime d K b m p⟩ := by
  unfold one
  rw [cut_eq]
  dsimp only
  rw [Bank.run_cost]
  exact congrArg (fun y : Mat K b p => Result.mk y (oneTime d K b m p))
    (g h le_rfl r f _ R)

def panels (d : Bank) (b : ℕ) (L : Rect K n m) (R : Rect K m p) :=
  tabulate (Bound.given (blocks n b)) fun k => one d b L R k.val

theorem panels_eq (g : d.Good) (h : 0 < b) (f : m ≤ b) (r : p ≤ b)
    (L : Rect K n m) (R : Rect K m p) :
    panels d b L R =
      ⟨fun k => slice (b:=b) L k.val * R,loopCost (blocks n b) (oneTime d K b m p)⟩ := by
  simp only [panels,one_eq g h f r,tabulate_uniform]

/-- Relink rows by quotient and remainder. No cell is recomputed. -/
def connect (h : 0 < b) (panels : Fin (blocks n b) → Mat K b p) : Result (Mat K n p) :=
  tabulate (Bound.given n) fun i =>
    ⟨panels (quotient b i) (residue h i),1+1+1+1+1+1⟩

theorem width_pos (m p : ℕ) : 0 < width m p := Nat.le_max_left ..

def run (d : Bank) (L : Rect K n m) (R : Rect K m p) : Result (Mat K n p) :=
  let b := width m p
  let z := panels d b L R
  let a := connect (width_pos m p) z.value
  ⟨a.value,1+1+1+1+1+1+1+1+z.cost+1+a.cost⟩

def time (d : Bank) (K : Type) [Field K] (n m p : ℕ) :=
  let b := width m p
  8 + loopCost (blocks n b) (oneTime d K b m p) + 1 + loopCost n 6

theorem selected (h : 0 < b) (L : Rect K n m) (i : Fin n) (j : Fin m) :
    slice (b:=b) L (quotient b i).val (residue h i) j = L i j := by
  simp [slice,quotient,residue,takeRow,Nat.div_add_mod,i.isLt]

theorem run_eq (g : d.Good) (L : Rect K n m) (R : Rect K m p) :
    run d L R = ⟨L * R,time d K n m p⟩ := by
  have h := width_pos m p
  have f : m ≤ width m p := le_trans (le_max_left ..) (le_max_right ..)
  have r : p ≤ width m p := le_trans (le_max_right ..) (le_max_right ..)
  simp only [run,panels_eq g h f r,connect,tabulate_uniform]
  congr 1
  ext i j
  simp only [Matrix.mul_apply,selected]

end
end FastLDMI.TimeSplit
