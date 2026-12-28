import GMP.Hues.Stamp
import GMP.Near.Bins.Intervals

/-!
# Sorting by the dense bin identifiers

The frequency table has one slot for each permitted identifier,
including zero. Empty slots cost one pair of endpoints and have
no cursor credit.
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Packed := Book × Shell.Groups

def digit (p : Book × ℕ) : Run ℕ :=
  Cost.bind (indexCode.run (p.1.1,p.2)) fun j =>
  Sparse.probe (p.1.2,j)

theorem digit_expr : Expr Bit digit := by
  certify_cost [indexCode.check,Sparse.probe_checked (F := Bit)]

def labelCode : Formula Bit label where
  run := digit
  check := digit_expr
  value := by
    intro p
    simp only [digit,Cost.bind,indexCode.value,Sparse.probe_eq,label]

def lenCode : Formula Bit (fun x : Book => x.1.size) := by fixed_formula
def binsCode : Formula Bit (fun x : Book => x.1.size+1) := by fixed_formula

def sort (x : Book) : Run Packed :=
  keep x (Near.Bins.directory lenCode binsCode labelCode x)

def many : Formula Bit (fun x : Packed => x.1.1.size+1) := by fixed_formula
def left : Formula Bit (fun x : Packed × ℕ => load x.1.2.1 x.2) := by fixed_formula

def spans (x : Packed) : Run (Packed × Near.Prefix.Directory) :=
  keep x (table many (Near.Bins.intervalFormula left) (0,0) x)

def layout (a : Data) := Cost.bind (build a) fun x => Cost.bind (sort x) spans

theorem sort_checked : Checked Bit sort :=
  Near.Bins.checkedDirectory lenCode binsCode labelCode

theorem spans_checked : Checked Bit spans :=
  checkedTable many (Near.Bins.intervalFormula left) (0,0)

theorem layout_checked : Checked Bit layout :=
  .pipe build_checked (.pipe sort_checked spans_checked)

variable {a : Data} {s : Sparse} {r g : Array ℕ} {d : Near.Prefix.Directory}

def Sorted (a : Data) (s : Sparse) (g r : Array ℕ) :=
  Near.Bins.Grouped a.size (a.size+1) (fun i => label ((a,s),i)) (g,r)

structure Layout (a : Data) (s : Sparse) (g r : Array ℕ) (d : Near.Prefix.Directory) : Prop where
  index : Indexed a a.size s
  sorted : Sorted a s g r
  spans : Near.Bins.Intervals (a.size+1) (load g) d

theorem sort_spec : ∃ c, ∀ a : Data, ∀ s, Indexed a a.size s →
    let z := sort (a,s)
    z.1.1 = (a,s) ∧ Sorted a s z.1.2.1 z.1.2.2 ∧ z.2 ≤ c*(a.size+1) := by
  obtain ⟨c,ok⟩ := Near.Bins.directory_spec lenCode binsCode labelCode
  refine ⟨c*2,?_⟩
  intro a s index
  obtain ⟨p,bill⟩ := ok (a,s) (fun i _ => index.bound _)
  exact ⟨rfl,p,bill.trans_eq (by dsimp only; ring)⟩

theorem spans_spec : ∃ c, ∀ a : Data, ∀ s g r, Sorted a s g r →
    let y := ((a,s),g,r)
    let z := spans y
    z.1.1 = y ∧ Near.Bins.Intervals (a.size+1) (load g) z.1.2 ∧
      z.2 ≤ c*(a.size+1) := by
  obtain ⟨c,ok⟩ := table_spec many (Near.Bins.intervalFormula left) (0,0)
  refine ⟨c*2,?_⟩
  intro a s g r index
  obtain ⟨p,bill⟩ := ok ((a,s),g,r)
  refine ⟨rfl,Near.Bins.intervals_of_exact p index.index.zero
    (fun _ _ le top => index.index.mono le top),?_⟩
  rw [Nat.mul_assoc c 2]
  exact bill.trans (Nat.mul_le_mul_left c (by dsimp only; omega))

end GMP.Hues.Private
