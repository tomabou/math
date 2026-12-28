import GMP.Time.Copy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tabulation from a checked evaluator

The table stores one value per index. The cost theorem includes
initialization, all calls of the evaluator, indexed writes and loop
control. It permits a nonconstant evaluation cost at individual indices.
-/

namespace GMP.Cost

open Finset

variable {F X Y : Type} [Field F] [DecidableEq F]

abbrev TableState (X Y : Type) := (X × ℕ) × Array Y

def tableCell (p : X × ℕ → Run Y) (i : ℕ) (t : TableState X Y) :
    Run (TableState X Y) :=
  bind (p (t.1.1,i)) (fun v => edit t i v)

def tableLoop (p : X × ℕ → Run Y) (t : TableState X Y) : Run (Array Y) :=
  let z := loop t.1.2 (tableCell p) t
  (z.1.2,z.2)

def table (p : X × ℕ → Run Y) (d : Y) (x : X × ℕ) : Run (Array Y) :=
  bind (extend x x.2 d) (tableLoop p)

theorem tableCell_checked (sx : Scalar F X) (sy : Scalar F Y)
    {p : X × ℕ → Run Y} (hp : Checked F p) :
    Checked F (fun z : ℕ × TableState X Y => tableCell p z.1 z.2) := by
  apply Checked.invoke (a := fun z : ℕ × TableState X Y => (z.2.1.1,z.1))
    (q := fun z : (ℕ × TableState X Y) × Y => edit z.1.2 z.1.1 z.2)
    (.pair sx .index) (.pair (.fst (.fst (.snd .arg))) (.fst .arg)) hp
  exact .update sy (.comp .fst .snd) (.fst (.fst .arg)) (.snd .arg)

theorem table_checked (sx : Scalar F X) (sy : Scalar F Y)
    {p : X × ℕ → Run Y} (hp : Checked F p) (d : Y) :
    Checked F (table p d) := by
  have h := Checked.loop (n := fun t : TableState X Y => t.1.2)
    (.snd (.fst .arg)) (tableCell_checked sx sy hp)
  have hloop : Checked F (tableLoop p) := .output h .snd
  exact .pipe (.extend sy (.snd .arg) (.lit sy d)) hloop

def tabulate (sx : Scalar F X) (sy : Scalar F Y)
    (p : Routine F (X × ℕ) Y) (d : Y) : Routine F (X × ℕ) (Array Y) :=
  ⟨table p.run d,table_checked sx sy p.checked d⟩

variable (p : X × ℕ → Run Y) (d : Y) (x : X) (n : ℕ)

private theorem table_prefix (k : ℕ) (h : k ≤ n) :
    let z := loop k (tableCell p) ((x,n),Array.replicate n d)
    z.1.1 = (x,n) ∧ z.1.2.size = n ∧
    z.2 = 1 + 4*k + ∑ i ∈ range k, (p (x,i)).2 ∧
    ∀ j, j < k → z.1.2[j]? = some (p (x,j)).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨val,len,cost,prior⟩ := ih (by omega)
    rw [loop_succ]
    simp only [tableCell,bind,edit,write,val,Array.size_setIfInBounds,len,cost,true_and,
      Finset.sum_range_succ]
    refine ⟨by omega,?_⟩
    intro j hj
    rw [Array.getElem?_setIfInBounds]
    by_cases eq : k = j
    · subst j
      simp [len,show k < n by omega]
    simp only [eq,ite_false]
    exact prior j (by omega)

/-- The cost sums the costs of precisely the entries returned. -/
theorem table_spec :
    let z := table p d (x,n)
    z.1.size = n ∧ z.2 = 3 + 7*n + ∑ i ∈ range n, (p (x,i)).2 ∧
      ∀ j, j < n → z.1[j]? = some (p (x,j)).1 := by
  obtain ⟨_,len,cost,h⟩ := table_prefix p d x n n le_rfl
  refine ⟨len,?_,h⟩
  simp only [table,bind,extend,alloc,tableLoop,cost]
  omega

@[simp] theorem table_size : (table p d (x,n)).1.size = n :=
  (table_spec p d x n).1

theorem table_cost :
    (table p d (x,n)).2 = 3 + 7*n + ∑ i ∈ range n, (p (x,i)).2 :=
  (table_spec p d x n).2.1

theorem table_read {i : ℕ} (h : i < n) :
    read (table p d (x,n)).1 i d = ((p (x,i)).1,1) := by
  rw [read,(table_spec p d x n).2.2 i h]
  rfl

end GMP.Cost
