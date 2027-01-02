import NR53.HistoryModel
import NR53.Striped
import NR53.Survey
import NR53.WritePairs

/-! Immutable directory and scalar metadata for the simultaneous update. The global page counter starts at one because the terminal root will use address zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

section

abbrev Ledger (F : Type) := ℕ × Mem Slot × Recovery.Book F

def takenPages (l : Ledger F) := {j | 0 < j ∧ j < l.1}

def vacantPointer : Pointer := (false,0,0)
def vacantSlot := Slot.single vacantPointer
def zeroCard : Card := ((false,false,false),0,0,false,0)
def zeroSel : Selector := (0,0)

abbrev Bind (F : Type) := Survey × Ledger F × Front.MapData F × Mem ℤ × Grid F
namespace Bind
variable (x : Bind F)

def idx (j : ℕ) := x.2.1.1 + 2*j
def slot (j : ℕ) := x.2.1.2.1 j
def source (j : ℕ) := x.slot (x.1.old j)
def tag (u : Bool) (i : ℕ) : Card :=
  ((u,decide (i < x.1.m),false),x.1.old i,x.2.2.2.1 i,false,0)
def base := tab zeroCard x.1.extent (x.tag false)
def cards := striped x.1.now (fun _ => x.base) (x.tag true) x.1.extent

def chosen (i : ℕ) : Selector :=
  let j := x.1.now i
  let u := x.slot j
  if u.depth = 0 ∨ x.1.old i ≠ j then (u.depth,x.idx j) else u.table i

def tables := striped x.1.now (fun _ _ => zeroSel) x.chosen x.1.extent
def coeff := tab (0:F) x.1.extent (Front.rawNorm x.2.2.1)
def heads := tab vacantPointer x.1.extent (fun i => (x.slot i).head)
def links (l : Mem Pointer) (j : ℕ) :=
  if x.1.stays j then store l j (x.slot j).root else l

def asPair (j : ℕ) : Slot :=
  let u := (x.source j).head
  Slot.single (false,u.2.1,if x.1.old j = j then u.2.2 else x.1.old j)

def bigger (j : ℕ) := (x.source j).head.1 || x.1.mixed j

def change (y : Mem (Mem Selector)) (j : ℕ) :=
  if Front.wideAt x.2.2.1 j then
    if x.bigger j then
      if x.1.stays j then
        if x.1.mixed j then (x.slot j).extend (x.idx j+1) (y j) else x.slot j
      else Slot.single (true,x.idx j,0)
    else x.asPair j
  else x.source j

def slots := tab vacantSlot x.1.extent (x.change x.tables)

end Bind

end

/-! All pages are built with handles into shared tables. Old slots are read only until the two fresh pages for every pin have been written. -/
namespace Bind

section
variable (x : Bind F)

def publish (h : Mem ℕ) (c : Mem (Mem Card)) (w : Mem F) (l : Mem Pointer)
    (j : ℕ) := storeSeed (seed x.1.extent (x.1.keyAt h j) j (c j) x.2.2.2.2 w (x.links l j))

def pages := writePairs x.2.1.2.2 x.2.1.1 (x.publish x.1.hits x.cards x.coeff x.heads)
  (fun j => junction F x.1.extent (x.tables j)) x.1.extent

def result : Ledger F := (x.idx x.1.extent,x.slots,x.pages)

theorem keep : Set.EqOn x.2.1.2.2 x.pages (takenPages x.2.1) :=
  fun _ t => (write_keep _ _ _ _ _ t.2).symm

theorem fresh {j : ℕ} : x.idx j ∉ takenPages x.2.1 := by
  intro t
  exact (Nat.le_add_right _ _).not_gt t.2

theorem protect : takenPages x.2.1 ⊆ takenPages x.result := by
  intro i v
  exact ⟨v.1,lt_of_lt_of_le v.2 (Nat.le_add_right _ _)⟩

theorem extend {j : ℕ} (l : j < x.1.extent) (pos : 0 < x.2.1.1) :
    insert (x.idx j+1) (insert (x.idx j) (takenPages x.2.1)) ⊆ takenPages x.result := by
  intro i v
  rcases v with rfl|(rfl|e)
  · change 0 < x.idx j+1 ∧ x.idx j+1 < x.idx x.1.extent
    unfold idx; omega
  · change 0 < x.idx j ∧ x.idx j < x.idx x.1.extent
    unfold idx; omega
  exact x.protect e

theorem pos (l : 0 < x.2.1.1) : 0 < x.result.1 :=
  lt_of_lt_of_le l (Nat.le_add_right _ _)

theorem records {j : ℕ} (l : j < x.1.extent) :
    x.pages (x.idx j) =
      storeSeed (seed x.1.extent (x.1.keyAt x.1.hits j) j
        (x.cards j) x.2.2.2.2 x.coeff (x.links x.heads j)) ∧
    x.pages (x.idx j+1) = junction F x.1.extent (x.tables j) :=
  write_both _ _ _ _ l

end

/-! Primitive tests and arithmetic used by the update. The two slot pointers and the depth and table handle form a fixed product. -/
section
variable {x : X → Bind F} {i : X → ℕ} {y : X → Mem (Mem Selector)}
  {c : X → Mem (Mem Card)} {w : X → Mem F} {h : X → Mem ℕ} {l : X → Mem Pointer}

theorem fix_ptr : Fixed F (fun _ : X => vacantPointer) :=
  (Fixed.bit false).pair ((Fixed.num 0).pair (.num 0))

theorem fix_single {v : X → Pointer} (a : Fixed F v) :
    Fixed F (fun i => Slot.single (v i)) :=
  (a.pair a).pair ((Fixed.num 0).pair ((Fixed.num 0).pair (.num 0)).empty)

/-! One branch per new pin, accounting separately for a page header and for the possible publication of the table of selectors. -/

end

end Bind

end NR53.Packing
