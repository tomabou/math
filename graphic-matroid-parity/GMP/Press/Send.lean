import GMP.Press.Keep
import GMP.Panels.Delta.Submit
import GMP.Evolution.Writer

/-! # Send the descriptor to the printer and the tree edit buffer -/

namespace GMP.Press

open GMP.Cost GMP.Panels GMP.Panels.Commit GMP.Queries GMP.Near.Fixed GMP.Plugs
open GMP.Panels.FrozenChart

variable {W : Type} {ask : Plugs.Get W} {c d i q : ℕ}
  {a : Bool} {v : Plugs.Source W} {U : Plugs.Store} {g : Dispatch.Advance}
open Thresholds (Book)
variable {o : Kit W} {out : Axis.Tape} {K : Thresholds.Book}
  {r : Axis.Cell} {n : ℕ}


abbrev Cabinet (W : Type) := Kit W × Axis.Tape × Delta.Room W
abbrev Roll (W : Type) := Thresholds.Book × Cabinet W

def deliver (ask : Plugs.Get W) (z : Roll W × Dispatch.Advance) :
    Run (Roll W × Bool × Array ℕ) :=
  let S := z.1.2
  Cost.bind (Cost.frame (add ask) ((S.2.2,z.2),(z.1.1,S.1,S.2.1),z.2)) fun a =>
  let y := Cost.frame (Delta.send ask).run (a.2,a.1)
  let w := y.1.1
  (((w.1,w.2.1,w.2.2,y.1.2.1),y.1.2.2),y.2)

def send (ask : Plugs.Get W) : Records.Editor (Roll W) :=
  ⟨deliver ask,by unfold deliver; certify_cost [add_checked ask,(Delta.send ask).checked]⟩

theorem send_eq (ask : Plugs.Get W) (K : Thresholds.Book) (o : Kit W)
    (t : Axis.Tape) (u : Delta.Room W) (g : Dispatch.Advance) :
    let a := add ask ((K,o,t),g)
    let y := (Delta.send ask).run (u,g)
    (send ask).run ((K,o,t,u),g) =
      (((a.1.1,a.1.2.1,a.1.2.2,y.1.1),y.1.2),a.2+y.2+1) := by
  simp only [send,deliver,Cost.bind,Cost.frame,Nat.add_assoc]

end GMP.Press
