import GMP.Panels.Thick.Interface

/-!
# Reading a previous numerical state

One array holds the previous states. The most recent state remains
outside that array. Opening a previous state exchanges it with the
current one. The second exchange restores both owners. An index equal
to the length of the array selects the current state directly.
-/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


abbrev ShelfOf (Y : Type) := Array Y × Y
abbrev Files (E Y : Type) := E × ShelfOf Y

def atDate (a : ShelfOf Y) (i : ℕ) := a.1[i]?.getD a.2

def flip (a : ShelfOf Y) (i : ℕ) := exchangeCell (i,a)

theorem flip_eq (a : ShelfOf Y) (i : ℕ) : (flip a i).1.2 = atDate a i := by
  by_cases le : i < a.1.size <;> simp [flip,exchangeCell,atDate,le]

theorem flip_cost (a : ShelfOf Y) (i : ℕ) : (flip a i).2 ≤ 5 := by
  unfold flip exchangeCell
  split <;> simp

theorem twice (a : ShelfOf Y) (i : ℕ) :
    (flip (flip a i).1 i).1 = a := by
  by_cases le : i < a.1.size <;> simp [flip,exchangeCell,le]

abbrev Reader (E Y X Z : Type) :=
  (E × Y) × X → Run ((E × Y) × Z)

def consult (f : Reader E Y X Z) (v : Files E Y × ℕ × X) : Run (Files E Y × Z) :=
  Cost.bind (frame exchangeCell ((v.1.1,v.2),v.2.1,v.1.2)) fun w =>
  Cost.bind (frame f ((w.1.2.1,w.2.1),(w.1.1,w.2.2),w.1.2.2)) fun u =>
  Cost.bind (frame exchangeCell ((u.2.1.1,u.2.2),u.1.1,u.1.2,u.2.1.2)) fun y =>
    ret ((y.1.1,y.2),y.1.2)

theorem consult_checked (cell : Cell Bit Y) {f : Reader E Y X Z} (ok : Checked Bit f) :
    Checked Bit (consult f) := by
  unfold consult
  certify_cost [Checked.exchangeCell cell,ok]

end GMP.Vault
