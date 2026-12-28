import GMP.Evolution.Delta
import GMP.Evolution.Scalar
import GMP.Panels.Schedule.Labels
import GMP.Queries.Bounds.Setup

/-!
# Ownership of the arrays installed for the short batch

Labels and the static tables needed by the local arithmetic are
constructed in separate passes. Each copy of a table has a cost.
The original history is moved to the registry without copying.
-/

namespace GMP.Records

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack

def fromOffice (x : Shelf.Office W × ℕ) :=
  ((x.1.1.2.1.1.1.1,Shelf.ledger x.1.1,x.1.1.1),x.2)

def nameCode : Formula Bit (fun z : Shelf.Office W × ℕ => deposit (fromOffice z)) :=
  Formula.focus (h := fromOffice) (by unfold fromOffice Shelf.ledger; certify_cost) depositCode

def marks (x : Shelf.Office W) :=
  Shelf.develop (Classes.blank Tracks.blank) nameCode x

def copies : Shelf.Office W → Run Plugs.Record :=
  Kernel.two (fun x => Kernel.duplicate Shell.Meta.blank (Shelf.ledger x.1))
    (fun x => Kernel.duplicate Plugs.empty x.1.1)

def lists : Shelf.Office W → Run (Posts.ArrayOf Tracks.Badge × Plugs.Record) :=
  Kernel.two marks copies

theorem lists_checked :
    Checked Bit (fun x : Shelf.Office W => keep x (lists x)) := by
  refine Kernel.two_checked (Shelf.develop_checked _ nameCode) (Kernel.two_checked ?_ ?_)
  · exact Kernel.duplicate_checked _ (by unfold Shelf.ledger; certify_cost) (by certify_cost)
  exact Kernel.duplicate_checked _ (by certify_cost) (by certify_cost)

def inputs (x : Shelf.Office W) : Bounds.Args :=
  (x.1.2.1.1.1.1,x.1.2.1.1.1.2,x.2.1.2.1.1.1,0,0)

def boot (x : Shelf.Office W) : Run Bounds.Header := Bounds.start (inputs x)

theorem boot_checked :
    Checked Bit (fun x : Shelf.Office W => keep x (boot x)) := by
  have v : View Bit (inputs (W := W)) := by unfold inputs; certify_cost
  exact Checked.frame Bounds.start_checked |>.input (.save (by certify_cost) v)

end GMP.Records
