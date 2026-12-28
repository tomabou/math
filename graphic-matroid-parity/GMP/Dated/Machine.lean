import GMP.Dated.Update

/-!
# One checked preparation for the current day
-/

namespace GMP.Dated

open GMP.Panels GMP.Cost GMP.Queries GMP.Near
open GMP.Tour.History (Data)

variable {W : Type}

abbrev Result (F : Thick.Device W Data) :=
  Atlas.Store × Registry.Header × Registry.Tools × Pivots.Origin × Current F

def combine (F : Thick.Device W Data) (y : Static × Current F) : Result F :=
  (y.1.1,y.1.2.1,y.1.2.2.1,y.1.2.2.2,y.2)

def prepare (F : Thick.Device W Data) (x : Input F) : Run (Result F) :=
  Cost.bind (atlas F x) fun p =>
    let y := frame (update F) p
    (combine F y.1,y.2)

theorem combine_move (F : Thick.Device W Data) : Move Bit (combine F) := by
  unfold combine
  certify_cost

theorem prepare_checked (F : Thick.Device W Data) : Checked Bit (prepare F) :=
  .pipe (atlas_checked F) (.output (.frame (update_checked F)) (combine_move F))

variable {F : Thick.Device W Data} {v : Data} {roll : Press.Roll W}
  {kit : Thick.Kit W F.D} {head : Registry.Header} {z : F.Y}

def work (head : Registry.Header) (tools : Registry.Tools) (p : Pivots.Origin)
    (out : Axis.Tape) : Atlas.Build := ((tools,head,out,p.2.1),p.1,p.2.2)

theorem atlas_eq (F : Thick.Device W Data) (head : Registry.Header) (tools : Registry.Tools)
    (p : Pivots.Origin) (v : Data) (roll : Press.Roll W) (kit : Thick.Kit W F.D) :
    let u := Atlas.prepare (work head tools p roll.2.2.1)
    atlas F (head,tools,p,v,roll,kit) = (( (u.1,head,tools,p),head.2.2,v,roll,kit),u.2) :=
  rfl

theorem prepare_eq
    (eq : (F.prepare.run (Vault.today kit roll head.2.2 v)).1 =
      (Vault.today kit roll head.2.2 v,z)) (tools : Registry.Tools) (p : Pivots.Origin) :
    let u := Atlas.prepare (work head tools p roll.2.2.1)
    prepare F (head,tools,p,v,roll,kit) =
      ((u.1,head,tools,p,(kit,z),(Tour.Quick.prepare.run v).1,roll),
        u.2 + ((F.prepare.run (Vault.today kit roll head.2.2 v)).2 +
           (Tour.Quick.prepare.run v).2 + 1) + 1) := by
  simp only [prepare,atlas_eq,Cost.bind,frame,update_eq eq,combine]

end GMP.Dated
