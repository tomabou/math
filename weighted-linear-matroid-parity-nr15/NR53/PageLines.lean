import NR53.PackBoard
import NR53.Book

/-! Heavy axes at the end of each line. Locations 0 and 1 are the incoming test and the fixed source. Unused gate slots do not stand for axes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
namespace Board
variable (x : Board)

def long (i : ℕ) := x.actual i && x.late i
def early (b : Bool) (i : ℕ) :=
  x.live i && !(x.long i) && decide (x.row i = b)
def first (b : Bool) := enumerate (x.early b) x.n
def line (b : Bool) := cat (x.first b) (x.slice true b)
def start (b : Bool) := 2+(x.first b).1
def oldAt (b : Bool) :=
  tab x.n (x.n+2) (fun j => if j < 2 then x.n else (x.line b).2 (j-2))
def indexAt (i : ℕ) :=
  2 + back (x.line (x.row i)) i
def ids := tab 0 x.n x.indexAt

theorem listed_first (b : Bool) : Listed (x.first b) (fun i : Fin x.n =>
    x.live i.val = true ∧ x.long i.val = false ∧ x.row i.val = b) :=
  listed _ fun _ => by simp [early,and_assoc]

theorem listed_line (b : Bool) : Listed (x.line b) (fun i : Fin x.n =>
    x.live i.val = true ∧ x.row i.val = b) := by
  apply ((x.listed_first b).cat (x.listed_slice true b) ?_).replace
  · intro i
    simp only [long,actual,Bool.and_eq_true]
    grind
  · intro i a v
    have e := a.2.1
    simp [long,v.1,v.2.1] at e

theorem locate (i : Fin x.n) :
    x.ids i.val = 2 + back (x.line (x.row i.val)) i.val :=
  tab_in _ _ i.isLt

theorem lineLength (b : Bool) :
    2 + (x.line b).1 = x.start b + (x.slice true b).1 := (Nat.add_assoc _ _ _).symm

theorem firstSlot (b : Bool) : x.oldAt b 1 = x.n := by
  simp [oldAt]

theorem positive (i : Fin x.n) : 0 < x.ids i.val := by rw [x.locate];omega

theorem address {i : Fin x.n} (w : x.live i.val = true) (r : x.row i.val = b) :
    x.ids i.val < x.start b + (x.slice true b).1 ∧
      x.oldAt b (x.ids i.val) = i.val := by
  obtain ⟨e,m⟩ := (x.listed_line b).address (i:=i) ⟨w,r⟩
  have h := (x.listed_line b).le
  rw [x.locate,r,← x.lineLength]
  refine ⟨by omega,?_⟩
  rw [oldAt,tab_in _ _ (by omega : 2+back (x.line b) i.val < x.n+2),ite_eq_right (by omega),
    Nat.add_sub_cancel_left,m]

/-! The two inverse maps agree on the light prefix and give consecutive addresses on each heavy strip. -/
theorem known (i : Fin x.n) (r : x.row i.val = b) (j : ℕ)
    (v : j < (x.line b).1) (e : (x.line b).2 j = i.val) :
    x.ids i.val = 2+j := by
  have w := (x.listed_line b).location ⟨j,v⟩
  change back (x.line b) ((x.line b).2 j) = j at w
  rw [e] at w
  rw [x.locate,r,w]

theorem headLow (i : Fin x.n) (w : x.live i.val = true)
    (r : x.row i.val = b) (p : x.long i.val = false) :
    x.ids i.val < x.start b := by
  obtain ⟨v,t⟩ := (x.listed_first b).address (i:=i) ⟨w,p,r⟩
  have e : back (x.first b) i.val < (x.line b).1 :=
    v.trans_le (Nat.le_add_right _ _)
  rw [x.known i r _ e ((cat_left v).trans t),start]
  omega

theorem numbered (b : Bool) (j : Fin (x.slice true b).1) :
    x.ids ((x.slice true b).2 j.val) = x.start b + j.val := by
  let i := (x.listed_slice true b).atId j
  have r : x.row i.val = b := ((x.listed_slice true b).hit j).2.2
  have u : (x.first b).1+j.val < (x.line b).1 := Nat.add_lt_add_left j.isLt _
  exact (x.known i r _ u (cat_right j.isLt)).trans (Nat.add_assoc _ _ _).symm

theorem lightPart (j : Fin x.shared.1) (u : j.val < (x.strip false).1) :
    x.shared.2 j.val = (x.strip false).2 j.val := by
  have w : j.val < x.withRows.1 := u.trans_le (Nat.le_add_right _ _)
  exact (cat_left w).trans (cat_left u)

theorem rowPart (i : Fin (x.slice true true).1) :
    x.shared.2 ((x.strip false).1+i.val) = (x.slice true true).2 i.val := by
  have w : (x.strip false).1+i.val < x.withRows.1 := Nat.add_lt_add_left i.isLt _
  exact (cat_left w).trans (cat_right i.isLt)

theorem colPart (i : Fin (x.slice true false).1) :
    x.shared.2 (x.withRows.1+i.val) = (x.slice true false).2 i.val :=
  cat_right i.isLt

end Board

end NR53.Packing
