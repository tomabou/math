import GMP.Tour.History.Backward
import GMP.Tour.Update

/-!
# Public history routines

The header consists of the initial rank array, vertex count including
the marker, number of tokens, bit depth, and current date. Append takes
a list of changed one-based physical edge ids. No initial rank, graph
or earlier movement array is copied when extending the history.
-/

namespace GMP.Tour.History

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Header := Points × ℕ × ℕ × ℕ × ℕ
abbrev Data := Header × Store

def make (p : Points) (n bits : ℕ) : Run Data :=
  Cost.bind (Cost.add n 1) fun V =>
  Cost.bind (size p) fun L =>
  keep (p,V,L,bits,0) (newArray (Y := Atlas) ())

def init (d : GMP.Input) (a : Array Tree.Row) (bits : ℕ) :=
  Cost.bind (setup d a) fun p => make p d.1 bits

def lookup (h : Data) (t x : ℕ) :=
  Cost.bind (fetch h.1.1 x) fun pos =>
  travelTo h.2 (h.1.2.2.2.1,t,false) pos

def current (h : Data) := lookup h h.1.2.2.2.2

def between (a : Store) (bits i j x : ℕ) :=
  Cost.bind (travelTo a (bits,i,true) x) fun y =>
  travelTo a (bits,j,false) y

def push (h : Data) (x : Atlas) : Run Data :=
  Cost.bind (Cost.add h.1.2.2.2.2 1) fun s =>
  Cost.bind (History.extend (h.1.2.2.1,h.1.2.2.2.1,s) h.2 x) fun a =>
  ret ((h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,s),a)

def append (h : Data) (ids : Array ℕ) :=
  Cost.bind (update (current h) ids h.1.2.1 h.1.2.2.1 h.1.2.2.2.1) (push h)

section Syntax

variable {E F : Type} [Field F] [DecidableEq F]

theorem checkedMake :
    Checked F (fun z : (ℕ × ℕ) × Points => make z.2 z.1.1 z.1.2) := by
  unfold make
  apply letChecked
  · certify_cost
  apply letChecked
  · certify_cost
  have mv : Move F (fun z : (((ℕ × ℕ) × Points) × ℕ) × ℕ =>
      ((z.1.1.2,z.1.2,z.2,z.1.1.1.2,0),())) :=
    .comp (by certify_cost) (.save .unit (.lit .unit ()))
  exact .input mv (.frame checkedEmpty)

theorem checkedInit {d : E → GMP.Input} {a : E → Array Tree.Row} {bits : E → ℕ}
    (hd : View F d) (ha : View F a) (hb : View F bits) :
    Checked F (fun z => keep z (init (d z) (a z) (bits z))) := by
  have mv : Move F (fun z : E × Points => (z.1,((d z.1).1,bits z.1),z.2)) :=
    .comp (.split (.save (.pair .index .index) (.pair (.fst hd) hb)) .arg) .assoc
  exact .pipe (checkedSetup hd ha) (.input mv (.frame checkedMake))

theorem checkedLookup {t : Header → ℕ} (ht : View F t) :
    RankReader F (fun z : Data => lookup z (t z.1)) := by
  unfold RankReader lookup
  apply letKeep
  · certify_cost
  let X := (Header × ℕ) × ℕ
  have head : View F (fun z : X => z.1.1) := by certify_cost
  have work := checkedTravelTo (.pair (.fst (.snd (.snd (.snd head))))
    (.pair (.comp head ht) (.lit .bit false))) (.snd .arg)
  have mv : Move F (fun z : (Data × ℕ) × ℕ =>
      (((z.1.1.1,z.1.2),z.2),z.1.1.2)) := by certify_cost
  have back : Move F (fun z : (X × Store) × ℕ => (((z.1.1.1.1,z.1.2),z.1.1.1.2),z.2)) :=
    by certify_cost
  exact .input mv (.output work back)

theorem checkedCurrent : RankReader F current :=
  checkedLookup (F := F) (t := fun z => z.2.2.2.2) (.snd (.snd (.snd (.snd .arg))))

theorem checkedBetween {bits i j x : E → ℕ} (hb : View F bits) (hi : View F i)
    (hj : View F j) (hx : View F x) :
    Checked F (fun z : E × Store => keep z (between z.2 (bits z.1) (i z.1) (j z.1) (x z.1))) := by
  have one := checkedTravelTo (.pair hb (.pair hi (.lit .bit true))) hx
  have two := checkedTravelTo (E := E × ℕ) (.pair (.comp (.fst .arg) hb)
    (.pair (.comp (.fst .arg) hj) (.lit .bit false))) (.snd .arg)
  have mv : Move F (fun z : (E × Store) × ℕ => ((z.1.1,z.2),z.1.2)) := by certify_cost
  have back : Move F (fun z : ((E × ℕ) × Store) × ℕ => ((z.1.1.1,z.1.2),z.2)) := by certify_cost
  exact .pipe one (.input mv (.output two back))

theorem checkedPush : Checked F (fun z : Data × Atlas => push z.1 z.2) := by
  unfold push
  apply letChecked
  · certify_cost
  have mv : Move F (fun z : (Data × Atlas) × ℕ =>
      ((z.1.1.1.1,z.1.1.1.2.1),(z.1.1.1.2.2.1,z.1.1.1.2.2.2.1,z.2),z.1.1.2,z.1.2)) :=
    by certify_cost
  have out : Move F (fun z : (Points × ℕ) × Params × Store =>
      ((z.1.1,z.1.2,z.2.1.1,z.2.1.2.1,z.2.1.2.2),z.2.2)) := by certify_cost
  exact .pipe (.input mv (.frame checkedExtend)) (.value out)

private theorem checkedAppendVia {f : Data × Array ℕ → Run Atlas}
    (h : Checked F (fun z => keep z (f z))) :
    Checked F (fun z => Cost.bind (f z) (push z.1)) :=
  .pipe h (.input (.split .fst .arg) checkedPush)

theorem checkedAppendMovement : Checked F (fun z : Data × Array ℕ => append z.1 z.2) := by
  have dims : View F (fun z : Data × Array ℕ => z.1.1.2) := by certify_cost
  have work := checkedUpdate (checkedCurrent.left (X := Array ℕ)) (.snd .arg)
    (.fst dims) (.fst (.snd dims)) (.fst (.snd (.snd dims)))
  exact checkedAppendVia (f := fun z => update (current z.1) z.2 z.1.1.2.1
    z.1.1.2.2.1 z.1.1.2.2.2.1) work

end Syntax
end GMP.Tour.History
