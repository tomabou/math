import GMP.Time.Search.ChartRank
import GMP.Time.Expression

/-!
# Checked elementary probes in the initial interval array

The numerical oracle here consists entirely of two single-cell reads,
four two-sided interval tests, and scalar arithmetic. Coupling the two
reads with their proof makes the computational contribution of a
physical contact explicit.
-/

namespace GMP.Search.Probe

open GMP.Cost GMP.Graphic

abbrev Row := Tree.Row
abbrev Rows := Array Row
abbrev Pair := ℕ × ℕ

theorem row_scalar : Scalar Bit Row := .pair .bit (.pair .index .index)
theorem pair_scalar : Scalar Bit Pair := .pair .index .index

def member (z : Pair × ℕ) : Run Bit :=
  branch (le z.1.1 z.2)
    (fun _ => branch (lt z.2 z.1.2) (fun _ => ret 1) (fun _ => ret 0))
    (fun _ => ret 0)

theorem member_checked : Expr Bit member := by
  apply Expr.branch (b := fun z : Pair × ℕ => le z.1.1 z.2)
    (p := fun z => branch (lt z.2 z.1.2) (fun _ => ret 1) (fun _ => ret 0))
    (q := fun _ => ret 0)
  · exact .idx .le (.fst (.fst .arg)) (.snd .arg)
  · exact Expr.branch (F := Bit) (X := Pair × ℕ) (Y := Bit) (b := fun z => lt z.2 z.1.2) (p := fun _ => ret 1) (q := fun _ => ret 0)
      (.idx .lt (.snd .arg) (.snd (.fst .arg))) (.value .field (.lit .field 1))
      (.value .field (.lit .field 0))
  exact .value .field (.lit .field 0)

@[simp] theorem member_val (I : Pair) (x : ℕ) :
    (member (I,x)).1 = Intervals.indicator I x := by
  simp only [member,branch,le,lt,ret,Intervals.indicator,decide_eq_true_eq]
  split_ifs <;> simp_all

theorem member_cost (I : Pair) (x : ℕ) : (member (I,x)).2 ≤ 4 := by
  by_cases h : I.1 ≤ x <;> by_cases k : x < I.2 <;> simp [member,branch,le,lt,ret,h,k]

def test : Pair × Pair → Run Bit :=
  combine fsub (fun z => member (z.1,z.2.1)) (fun z => member (z.1,z.2.2))

theorem test_checked : Expr Bit test :=
  .combine .sub (.input (.pair (.fst .arg) (.fst (.snd .arg))) member_checked)
    (.input (.pair (.fst .arg) (.snd (.snd .arg))) member_checked)

@[simp] theorem test_val (I : Pair) (i j : ℕ) :
    (test (I,i,j)).1 = Intervals.test I i j := by
  simp only [test,combine_val,member_val,fsub,Intervals.test]

theorem test_cost (I : Pair) (i j : ℕ) : (test (I,i,j)).2 ≤ 12 := by
  simp only [test,combine_cost,fsub]
  have := member_cost I i
  have := member_cost I j
  omega

def entry (z : Row × Row) : Run Bit :=
  branch (ret z.1.1)
    (fun _ => branch (ret z.2.1) (fun _ => ret 0) (fun _ => test (z.1.2,z.2.2)))
    (fun _ => ret 0)

theorem entry_checked : Expr Bit entry := by
  apply Expr.branch (b := fun z : Row × Row => ret z.1.1)
    (p := fun z => branch (ret z.2.1) (fun _ => ret 0) (fun _ => test (z.1.2,z.2.2)))
    (q := fun _ => ret 0)
  · exact .value .bit (.fst (.fst .arg))
  · exact Expr.branch (F := Bit) (X := Row × Row) (Y := Bit) (b := fun z => ret z.2.1) (p := fun _ => ret 0)
      (q := fun z => test (z.1.2,z.2.2)) (.value .bit (.fst (.snd .arg)))
      (.value .field (.lit .field 0))
      (.input (.pair (.snd (.fst .arg)) (.snd (.snd .arg))) test_checked)
  exact .value .field (.lit .field 0)

@[simp] theorem entry_val (x y : Row) : (entry (x,y)).1 = Intervals.entry x y := by
  cases hx : x.1 <;> cases hy : y.1 <;> simp [entry,branch,ret,Intervals.entry,hx,hy]
  exact test_val _ _ _

theorem entry_cost (x y : Row) : (entry (x,y)).2 ≤ 14 := by
  have h : (test (x.2,y.2)).2 ≤ 12 := test_cost _ _ _
  cases hx : x.1 <;> cases hy : y.1 <;> simp [entry,branch,ret,hx,hy] ; omega

def symmetric : Row × Row → Run Bit :=
  combine fadd entry (fun z => entry (z.2,z.1))

theorem symmetric_checked : Expr Bit symmetric :=
  .combine .add entry_checked (.input (.pair (.snd .arg) (.fst .arg)) entry_checked)

@[simp] theorem symmetric_val (x y : Row) :
    (symmetric (x,y)).1 = Intervals.symmetric x y := by
  simp only [symmetric,combine_val,entry_val,fadd,Intervals.symmetric]

theorem symmetric_cost (x y : Row) : (symmetric (x,y)).2 ≤ 32 := by
  simp only [symmetric,combine_cost,fadd]
  have := entry_cost x y
  have := entry_cost y x
  omega

def probe : Rows × Pair → Run Bit :=
  apply₂ symmetric (fun z => Cost.read z.1 z.2.1 Tree.blank) (fun z => Cost.read z.1 z.2.2 Tree.blank)

theorem probe_checked : Expr Bit probe :=
  .apply₂ symmetric_checked
    (.read row_scalar (.fst .arg) (.fst (.snd .arg)) (.lit row_scalar Tree.blank))
    (.read row_scalar (.fst .arg) (.snd (.snd .arg)) (.lit row_scalar Tree.blank))

@[simp] theorem probe_val (a : Rows) (i j : ℕ) :
    (probe (a,i,j)).1 = Intervals.symmetric (Tree.row a i) (Tree.row a j) :=
  symmetric_val _ _

theorem probe_cost (a : Rows) (i j : ℕ) : (probe (a,i,j)).2 ≤ 37 := by
  rw [probe,apply₂_cost]
  exact Nat.add_le_add_right (Nat.add_le_add_left (symmetric_cost _ _) _) _

end GMP.Search.Probe

