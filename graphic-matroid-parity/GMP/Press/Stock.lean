import GMP.Press.Ready
import GMP.Panels.Delta.Initial
import GMP.Panels.Schedule.Assemble
import GMP.Panels.Schedule.LocalPlans

/-! # Restoring a second copy of the physical lookup service -/

namespace GMP.Press

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack
variable {w' : W} {ε : Bool}


def paths (z : Kernel.Feed) : Run Trail.Library :=
  Cost.bind (Kernel.stamp z) fun a => Kernel.library (z,a)

theorem paths_checked : Checked Bit (fun x => keep x (paths x)) := by
  have mv : Move Bit (fun z : Kernel.Scope × Trail.Library => (z.1.1,z.2)) := by certify_cost
  exact Checked.bind Kernel.stamp_read (.output Kernel.library_checked mv)

def directory (z : Shelf.Office W) := paths z.2.1.2

theorem directory_checked :
    Checked Bit (fun x : Shelf.Office W => keep x (directory x)) := by
  let X := Shelf.Prepared W × GMP.Input × Tour.History.Data
  have mv : Move Bit (fun x : Shelf.Office W => ((x.1,x.2.1.1,x.2.2),x.2.1.2)) := by
    certify_cost
  have back : Move Bit (fun z : X × Kernel.Feed × Trail.Library =>
      ((z.1.1,(z.1.2.1,z.2.1),z.1.2.2),z.2.2)) := by
    unfold X
    certify_cost
  exact Checked.output (.input mv (.frame paths_checked)) back

abbrev Pair := Array Tree.Row × Tour.Points

def pair (z : Shelf.Office W) : Run Pair :=
  Kernel.two (fun x => Kernel.duplicate Tree.blank x.2.1.2.2.2.rows)
    (fun x => Kernel.duplicate (0,0) x.2.2.1.1) z

theorem pair_checked : Checked Bit (fun x : Shelf.Office W => keep x (pair x)) :=
  Kernel.two_checked
    (Kernel.duplicate_checked Tree.blank (by certify_cost) (by certify_cost))
    (Kernel.duplicate_checked (0,0) (by certify_cost) (.pair .index .index))

def data (z : Shelf.Office W) : Run (Trail.Library × Pair × Plugs.Record) :=
  Kernel.two directory (Kernel.two pair (Kernel.two
    (fun x => Kernel.duplicate Shell.Meta.blank (Shelf.ledger x.1))
    (fun x => Kernel.duplicate Plugs.empty x.1.1))) z

theorem data_checked : Checked Bit (fun x : Shelf.Office W => keep x (data x)) := by
  refine Kernel.two_checked directory_checked (Kernel.two_checked pair_checked (Kernel.two_checked ?_ ?_))
  · exact Kernel.duplicate_checked _ (by unfold Shelf.ledger; certify_cost) (by certify_cost)
  exact Kernel.duplicate_checked _ (by certify_cost) (by certify_cost)

def join (z : (Trail.Library × Pair × Plugs.Record) × Delta.Pool W) :
    Shelf.Office W × Kit W :=
  let dim := z.2.1.1.2.1.1.1
  (z.2.1,((dim,z.1.2.1,z.1.1,z.1.2.2.1),z.2.2),z.1.2.2.2)

theorem join_move : Move Bit (join (W := W)) := by unfold join; certify_cost

def stock (prep : Shelf.ReadWords W) (x : Shelf.Office W) :=
  Cost.bind (keep x (data x)) fun u =>
    let y := Cost.frame (Delta.additional prep) (u.2,u.1)
    (join y.1,y.2)

theorem stock_checked (prep : Shelf.ReadWords W) : Checked Bit (stock prep) :=
  .pipe data_checked (.output (.input Move.swap (.frame (Delta.additional_checked prep))) join_move)

end GMP.Press
