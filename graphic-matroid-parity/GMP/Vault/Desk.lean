import GMP.Vault.Follows
import GMP.Console.Frames
import GMP.Inspect.Lift

/-! # Borrowing the current coordinate data for a scalar query -/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


variable {F : Thick.Device W Data} {ask : Shelf.Get W} {u : Records.Desk (Machine F)}

abbrev Desk (F : Thick.Device W Data) := Records.Desk (Machine F)

def currentShelf (F : Thick.Device W Data) : Console.Focus (Desk F) (Console.Shelf F) where
  R := ((Schedule.Packet × ℕ) × Array ℕ) × Press.Roll W × Array F.Y
  split z := (((z.1,z.2.1.1),z.2.1.2.1.1,z.2.1.2.1.2.2.1),
    ((z.2.1.2.1.2.1,z.2.1.2.1.2.2.2),z.2.2),z.2.1.2.2)
  join z := (z.1.1.1,(z.1.1.2,(z.1.2.1,z.2.1.1.1,z.1.2.2,z.2.1.1.2),z.2.2),z.2.1.2)
  split_ok := by certify_cost
  join_ok := by certify_cost
  restore _ := rfl

def currentDesk (F : Thick.Device W Data) : Console.Focus (Desk F) (Console.Desk F) :=
  (currentShelf F).trans (Console.Focus.first _ _)

def switch (z : Desk F × Keys) :=
  Console.classify (Console.sheet z.1.2.1.2.1.1.2.2.2,z.2)

def route (F : Thick.Device W Data) : Formula Bit (switch (F := F)) :=
  Formula.focus (h := fun z : Desk F × Keys => (Console.sheet z.1.2.1.2.1.1.2.2.2,z.2))
    (by unfold Console.sheet; certify_cost) Console.classifyCode

noncomputable def charge (F : Thick.Device W Data) (h : ℕ) :=
  2*(F.coefficient*(h+1)^F.exponent) + Console.overhead + (route F).bounded.choose + 1

theorem priced (F : Thick.Device W Data) : Poly (charge F) :=
  ((((Poly.const 2).mul ((Poly.const F.coefficient).mul
    ((Poly.arg.add (Poly.const 1)).pow F.exponent))).add (Poly.const Console.overhead)).add
      (Poly.const (route F).bounded.choose)).add (Poly.const 1)

theorem cost_le (F : Thick.Device W Data) (n : ℕ) :
    Console.cost F n + (route F).bounded.choose + 1 = charge F (Time.width n) := rfl

end GMP.Vault
