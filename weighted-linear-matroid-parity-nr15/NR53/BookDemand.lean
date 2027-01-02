import NR53.BookJump
import NR53.PageProgram

/-! Charge the dense test scan, layer selection, masking and retrieval of an immutable page. The bound uses only the charged global width. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

section

theorem fixed_len {X : Type} {q : X → Argument F} (h : Fixed F q) :
    Fixed F (fun x => len (q x)) := by
  have d := (Fixed.num 4).times ((h.fst.fst.fst.inc h.fst.fst.snd).inc (.num 1))
  exact ((fixed_size h).lt d).by_test (fixed_size h) d

theorem fixed_selector {X : Type} {q : X → Argument F} (h : Fixed F q) :
    Fixed F (fun x => selector (q x)) :=
  (fixed_page h).snd.snd.snd.snd.fst

variable {I : Type*} {T : I → ℝ} (q : I → Argument F)
  (h : Budget T) (d : ∀ i, (len (q i):ℝ) ≤ T i)
include h d

theorem paid_jump : Paid F q (fun i => selector (q i) (earliest (q i))) T := by
  have a := Fixed.var (F:=F) (X:=Argument F)
  have b := Fixed.var (F:=F) (X:=Argument F × ℕ)
  have u := ((fixed_selector b.fst).get b.snd).fst.asInt
  have e := (fixed_len a).argmax (b.fst.snd.get b.snd).isZero.neg ((Fixed.int 0).minus u) q h d
  exact (Paid.input.pair e).thenFixed ((fixed_selector b.fst).get b.snd) h

theorem paid_route : Paid F q (fun i => route (q i)) T := by
  let X := Argument F × Selector
  have a := Fixed.var (F:=F) (X:=X)
  have u := Fixed.var (F:=F) (X:=X × ℕ)
  have z := ((fixed_selector u.fst.fst).get u.snd).fst.eq u.fst.snd.fst
  have m := (fixed_len a.fst).payTab (.lit 0)
    (z.by_test (u.fst.fst.snd.get u.snd) (.lit 0))
    (fun i => (q i,selector (q i) (earliest (q i)))) h d
  have y := Paid.input.pair (paid_jump q h d)
  have r := Fixed.var (F:=F) (X:=X × Mem F)
  have v := r.fst.fst
  have s := ((fixed_page v).fst.snd.snd.neg).both ((Fixed.num 0).lt v.fst.snd.fst.snd.snd)
  have b := (v.fst.fst.pair ((v.fst.snd.fst.fst.pair (r.fst.snd.snd.pair (.num 0))).pair
    v.fst.snd.snd)).pair r.snd
  have c := s.branch b v
  exact (y.pair (y.seq m)).thenFixed
    ((v.fst.fst.pair ((v.fst.snd.fst.fst.pair c.fst.snd.fst.snd).pair c.fst.snd.snd)).pair c.snd) h

end

/-! Expand a deferred internal page only after the repeated-pivot jump. An internal record with zero deck length stores a partition snapshot. An expanded record has two gate slots even when empty. -/
section
open Packing

def pending (a : Argument F) := !root a && decide ((sheet a).1 = 0)
def keyOf (a : Argument F) := (input a).a
def rawInfo (a : Argument F) (i : ℕ) : Info :=
  ((sheet a).owner i,(sheet a).used i,(sheet a).row i)

def labelData (a : Argument F) : Header :=
  ((size a,keyOf a),tab (0,false,false) (size a) (rawInfo a))

def partitionOf (a : Argument F) := board (labelData a)

def priceAt (a : Argument F) (i : ℕ) :=
  let d := (sheet a).grade (size a)
  let q := (sheet a).grade i
  if (sheet a).flex i then if (sheet a).bypass i then q+d else q-d else q

def grades (a : Argument F) := tab 0 (size a) (priceAt a)
def firstSide (a : Argument F) := !(sheet a).row (pivot a)

def readCell (a : Argument F) (i j : ℕ) :=
  let g := (input a).data
  if i = size a then g (size a) j
  else if j = size a then 0 - g (size a) i
  else if (sheet a).owner i = (sheet a).owner j then 0
  else if priceAt a i + priceAt a j = 0 then g i j else 0

def expanded (a : Argument F) : Page F :=
  (partitionOf a).inner (readCell a) (grades a) (firstSide a) (pivot a) (link a)

def writePage (a : Argument F) (p : Page F) : Argument F :=
  ((a.1.1,a.1.2.1,store a.1.2.2 a.1.2.1.2.1 p),a.2)

def loadPage (a : Argument F) : Argument F :=
  let y := if pending a then writePage a (expanded a) else a
  ((a.1.1,a.1.2.1,y.1.2.2),a.2)

def arrive (a : Argument F) := loadPage (route a)

omit [DecidableEq F] in
theorem loaded (h : pending a = true) : loadPage a = writePage a (expanded a) := by
  rw [loadPage,ite_eq_left h];rfl

omit [DecidableEq F] in
theorem written (h : pending a = true) : page (loadPage a) = expanded a := by
  rw [loaded h];exact store_same _ _ _

omit [DecidableEq F] in
theorem stable (h : pending a ≠ true) : loadPage a = a := by
  rw [loadPage,ite_eq_right h]

theorem arrive_root (h : root a = true) : arrive a = a := by
  rw [arrive,route_root h]
  apply stable
  simp [pending,h]

end

end Book

end NR53.Recovery
