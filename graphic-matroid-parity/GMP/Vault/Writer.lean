import GMP.Vault.Refresh

/-! # Recording a pivot and activating the new tour on the last record -/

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

abbrev Parcel (F : Thick.Device W Data) :=
  ((Schedule.Packet × ℕ) × Bundle F × Records.Tables × Data) × Press.Roll W × Bool × Array ℕ

def incoming (ask : Shelf.Get W) (x : Desk F × Dispatch.Advance) : Run (Parcel F) :=
  frame (Press.send ask).run ((x.1.1,x.1.2.1.2.1.2,x.1.2.1.2.2,x.1.2.2),x.1.2.1.2.1.1,x.2)

def complete (F : Thick.Device W Data) (u : Parcel F) : Run (Desk F × Bool) :=
  Cost.bind (frame Tracks.commit ((u.1.1,u.2.1,u.1.2.1,u.1.2.2.1),u.1.2.2.2,u.2.2.2)) fun q =>
  Cost.bind (Cost.add q.1.1.2 1) fun d =>
    let p := frame (storeDay F) ((q.1.1,q.1.2.2.2,q.2.1),((q.1.2.1,q.1.2.2.1),q.2.2),d)
    (((p.1.1.1,(p.1.1.2.2,p.1.2.1,p.1.1.2.1),p.1.2.2),true),p.2)

def update (F : Thick.Device W Data) (ask : Shelf.Get W) (z : Desk F × Dispatch.Advance) :=
  Cost.bind (incoming ask z) fun u =>
    branch (ret u.2.2.1) (fun _ => complete F u)
      (fun _ => ret ((u.1.1,(u.2.2.2,(u.2.1,u.1.2.1),u.1.2.2.1),u.1.2.2.2),false))

theorem incoming_checked (ask : Shelf.Get W) :
    Checked Bit (incoming (F := F) ask) := by
  unfold incoming
  certify_cost [(Press.send ask).checked]

theorem complete_checked (total : Thick.Total F F.cost) :
    Checked Bit (complete F) := by
  unfold complete
  certify_cost [Tracks.commit_checked,store_checked total]

def writer (total : Thick.Total F F.cost) (ask : Shelf.Get W) :
    Posts.Writer (Desk F) :=
  ⟨update F ask,by unfold update; certify_cost [incoming_checked (F := F) ask,
    complete_checked total]⟩

end GMP.Vault
