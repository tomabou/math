import GMP.Vault.Service

/-! # Preparing the next set of coordinates in place -/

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
variable {roll : Press.Roll W} {box : Thick.Kit W F.D} {data : Data}
  {files : ShelfOf F.Y} {next : F.Y} {ids : Array ℕ} {T : Records.Tables}
  {arg : Dispatch.Advance} {cap : ℕ}

abbrev Loaded (F : Thick.Device W Data) := Data × Press.Roll W × Thick.Kit W F.D

def today (box : Thick.Kit W X) (u : Press.Roll W) (t : ℕ) (v : Data) : Today W X Data :=
  (box,u.2.2.2,u.2.2.1,t,v)

def refresh (F : Thick.Device W Data) (x : ℕ × Loaded F) :
    Run (Loaded F × F.Y) :=
  let u := x.2.2.1
  let y := frame F.prepare.run ((u.1,u.2.1),today x.2.2.2 u x.1 x.2.1)
  let z := y.1.2.1
  (((z.2.2.2.2,(y.1.1.1,y.1.1.2,z.2.2.1,z.2.1),z.1),y.1.2.2),y.2)

theorem refresh_checked (F : Thick.Device W Data) : Checked Bit (refresh F) := by
  have input : Move Bit (fun x : ℕ × Loaded F =>
      ((x.2.2.1.1,x.2.2.1.2.1),today x.2.2.2 x.2.2.1 x.1 x.2.1)) := by
    unfold today
    certify_cost
  have output : Move Bit (fun y : (Thresholds.Book × Press.Kit W) × Today W F.D Data × F.Y =>
      ((y.2.1.2.2.2.2,(y.1.1,y.1.2,y.2.1.2.2.1,y.2.1.2.1),y.2.1.1),y.2.2)) := by
    certify_cost
  have done := Checked.input input (Checked.output (.frame F.prepare.checked) output)
  exact done

theorem refresh_eq
    (eq : (F.prepare.run (today box roll t data)).1 = (today box roll t data,next)) :
    refresh F (t,data,roll,box) = (((data,roll,box),next),(F.prepare.run (today box roll t data)).2) := by
  simp only [refresh,frame,eq]
  rfl

def storeDay (F : Thick.Device W Data) (x : (Machine F × Data) × ℕ) :
    Run (Machine F × Data) :=
  Cost.bind (frame (refresh F) (x.1.1.2.2,x.2,x.1.2,x.1.1.1,x.1.1.2.1)) fun z =>
    let y := frame later (z.2.1,z.1,z.2.2)
    (( (y.1.1.2.1,y.1.1.2.2,y.1.2),y.1.1.1),y.2)

theorem store_checked (total : Thick.Total F F.cost) : Checked Bit (storeDay F) := by
  unfold storeDay
  certify_cost [refresh_checked F,later_checked total.dates]

theorem store_eq
    (eq : (F.prepare.run (today box roll t data)).1 = (today box roll t data,next))
    (files : ShelfOf F.Y) :
    storeDay F (((roll,box,files),data),t) =
      (((roll,box,(later (files,next)).1),data),(F.prepare.run (today box roll t data)).2+6) := by
  simp only [storeDay,frame,Cost.bind,refresh_eq eq]
  rfl

end GMP.Vault
