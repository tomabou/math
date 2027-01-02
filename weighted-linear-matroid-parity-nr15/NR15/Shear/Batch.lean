import NR15.Shear.Table
import NR15.Flag.MergeIds
import NR53.GridCost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

/-- The narrow schedule already accounts for all coordinates chosen as
a pivot. All other coordinates keep one adjusted price from start to end. -/
abbrev Layout (F : Type) := (Chart F × Mem ℕ) × (Mem ℕ × Mem ℕ) × Grid F

def order (x : Chart F) := Merge.sort (key x) (size x)
def inv (x : Chart F) := Merge.inverse (size x) (order x)
def times (x : Chart F) := tab 0 (size x) (fun i => prev x i (len x))
def layout (x : Chart F) : Layout F := ((x,times x),(order x,inv x),table x)

def flag (z : Layout F) (t i : ℕ) :=
  hit (bands z.1.1 t) (key z.1.1 (z.2.1.1 i))
def entry (z : Layout F) (i t : ℕ) :=
  let u := z.2.1.1 i
  if z.1.2 u = 0 then coef z.1.1 u t else 0

def batch (z : Layout F) : Windows.Batch F :=
  let x := z.1.1
  (((size x,cols x),limit x,len x),
    grid false (len x) (size x) (flag z),
    rectangle (size x) (len x) (entry z),
    z.2.2)

theorem ordered (e : i < size x) : order x i < size x := (Merge.perm ..).inside i e

theorem back (h : i < size x) : inv x i < size x ∧ order x (inv x i) = i :=
  Merge.inv (s:=((size x,fun _ => 0),key x)) h

theorem times_in (h : i < size x) : times x i = prev x i (len x) := tab_in _ _ h

theorem flag_in (a : t < len x) (h : i < size x) :
    (batch (layout x)).2.1 t i = hit (bands x t) (key x (order x i)) := by
  change grid false (len x) (size x) _ t i = _
  rw [grid,tab_in _ _ a,tab_in _ _ h]; rfl

theorem entry_in (h : i < size x) (a : t < len x) :
    (batch (layout x)).2.2.1 i t =
      if prev x (order x i) (len x) = 0 then coef x (order x i) t else 0 := by
  change rectangle (size x) (len x) _ i t = _
  rw [rectangle_in _ h a]
  simp only [entry,layout,times_in (ordered h)]

theorem support (m : Marks x q) (h : i < size x) (a : t < len x)
    (ne : (batch (layout x)).2.2.1 i t ≠ 0) :
    (batch (layout x)).2.1 t i := by
  rw [entry_in h a] at ne
  split at ne
  · rename_i b
    have w := ordered h
    have r := m.support t a _ w ne
    rw [m.span w le_rfl b.le (Nat.zero_le _) a.le,m.init _ w] at r
    rwa [flag_in a h]
  · exact (ne rfl).elim


end NR15.Shear
