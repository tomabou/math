import NR53.FileSetup
import NR53.CropWalk
import NR53.RemapProgram

/-! Reorder retained rows before columns, restrict all normalized vectors and translate every pin. Isolated external axes may be dropped. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Matrix Finset Skew Wedge
variable {F : Type} [Field F] [DecidableEq F] {n m r p h d o : ℕ}

abbrev Addresses := (ℕ × ℕ) × Mem ℕ × Mem ℕ
abbrev Shrink (F : Type) := Addresses × Tableau F × Replace.Packet F

def leafBits (n : ℕ) (x : Tableau F) (i : Fin n) := x.1.2.1 i.val
def leafFees (n : ℕ) (x : Tableau F) (i : Fin n) := x.2 i.val

structure Assign (a : Addresses) (e : Fin m ↪ Fin n) (side : Fin n → Bool) : Prop where
  size : a.1.1 = m
  bound : a.1.2 ≤ m
  label : ∀ i, a.2.1 i.val = (e i).val
  pos : ∀ i, a.2.2 (e i).val = i.val
  row : ∀ i, i.val < a.1.2 ↔ side (e i) = true

namespace Shrink
variable (x : Shrink F)

abbrev width := x.1.1.1
abbrev rows := x.1.1.2
abbrev label := x.1.2.1
abbrev pos := x.1.2.2
abbrev count := x.2.2.1
abbrev entries := x.2.2.2.1.2

def block := rectangle x.rows x.width (fun i j => x.2.1.1.2.2 (x.label i) (x.label j))
def table : Tableau F :=
  ((x.width,tab false x.width (fun i => decide (i < x.rows)),x.block),
    tab 0 x.width (fun i => x.2.1.2 (x.label i)))

def note (o : ℕ) : Replace.Directive :=
  let u := x.entries o
  (x.pos u.1,fun _ => 0,u.2.2.1,u.2.2.2.1,tab false x.width (fun i => u.2.2.2.2 (x.label i)))

def archive : Replace.Packet F :=
  (x.count,(x.width,tab (0,fun _ => 0,0,0,fun _ => false) x.count x.note),
    rectangle x.count x.width (fun o i => x.2.2.2.2 o (x.label i)))

def cropped := (x.table,x.archive)

def order : Contacts.Remap.Work F :=
  let a := tab 0 x.width id
  ((x.archive,x.table.2,x.table.1.2.1,x.table.1.2.2),x.rows,a,a)

end Shrink

end NR53.Branched
