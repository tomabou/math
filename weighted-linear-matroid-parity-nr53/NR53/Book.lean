import NR53.StemDescent
import NR53.PinsLocal

/-! A finite array of physical pages. An ordinary pointer stores the actual pair and tip. An internal pointer stores a page index. All repeated subcalls share the same read-only page data. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force

abbrev Pointer := Bool × ℕ × ℕ
abbrev Selector := ℕ × ℕ
abbrev Page (F : Type) := (ℕ × ℕ × Bool) × Heavy F × (Mem ℕ × Mem ℕ) ×
  Deck × Mem Selector × Mem Pointer
abbrev Book (F : Type) := Mem (Page F)
namespace Book
abbrev Argument (F : Type) := Labels.Raw F (Book F)
abbrev Log (F : Type) := Deck.Feed F (Name (Book F))

def page (a : Argument F) : Page F := a.1.2.2 a.1.2.1.2.1
def input (a : Argument F) := (page a).2.1
def size (a : Argument F) := (page a).1.1
def pivot (a : Argument F) := (page a).1.2.1
def root (a : Argument F) := (page a).1.2.2
def sheet (a : Argument F) := (page a).2.2.2.1
def rowAt (a : Argument F) := (page a).2.2.1.1
def colAt (a : Argument F) := (page a).2.2.1.2
def selector (a : Argument F) := (page a).2.2.2.2.1
def link (a : Argument F) := (page a).2.2.2.2.2
def child (a : Argument F) (i : ℕ) : Name (Book F) := (a.1.1,link a i,a.1.2.2)

def anchor (a : Argument F) := largest (fun i => !decide (a.2 i = 0)) (fun _ => 0) (size a)
def testRow (a : Argument F) := !(sheet a).row (anchor a)
def read (a : Argument F) (k : ℕ) := if k < size a then a.2 k else 0

def withRow (a : Argument F) : Grid F :=
  store (input a).data 0 (tab 0 ((input a).d+(input a).b) (fun j => read a (colAt a j)))

def withCol (a : Argument F) : Grid F :=
  tab (fun _ => 0) ((input a).c+(input a).a)
    (fun i => store ((input a).data i) 0 (0-read a (rowAt a i)))

def insert (a : Argument F) (b : Bool) : Grid F :=
  if root a then (input a).data else if b then withRow a else withCol a

def update (a : Argument F) (b : Bool) (D : Grid F) : Heavy F :=
  let m := input a
  (m.1,m.2.1,m.2.2.1,D,m.base.shared,m.base.ordinary,store m.base.gates 1 (b,0))

def heavy (a : Argument F) := update a (testRow a) (insert a (testRow a))

def chosen (a : Argument F) (r : Panel.Reply) (j : ℕ) :=
  let s := selector a j
  if s.1=1 then r.2.1 s.2 else if s.1=2 then r.2.2 s.2 else (sheet a).used j

def axis (a : Argument F) (r : Panel.Reply) (b : Bool) (i : ℕ) : Card :=
  let q := (sheet a).2 i
  ((chosen a r i, if i=size a+1 then b else q.1.2.1,q.1.2.2),q.2)

def refresh (a : Argument F) (r : Panel.Reply) (b : Bool) : Deck :=
  let q := sheet a
  (q.1,tab (q.2 0) q.1 (axis a r b))

def data (a : Argument F) (r : Panel.Reply) : Log F :=
  (refresh a r (testRow a),(heavy a).data,
    tab a.1 (size a) (child a),size a,pivot a)

end Book
end NR53.Recovery
