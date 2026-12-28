import GMP.Terrain.Copy
import GMP.Terrain.Reorder
import GMP.Near.Contact.Create

/-!
# Preserving the graph and producing three owned cluster stores
-/

namespace GMP.Terrain

open GMP.Cost GMP.Panels
open GMP.Reduction.ArrayCode (keep)

abbrev Triple := Cluster.Store × Cluster.Store × Cluster.Store
abbrev Prepared := Near.Contact.Base × Triple

def traversalMap (p : Raw) : Run (Raw × Array Tree.Node) :=
  Cost.bind (frame Tree.index p) fun t =>
  keep (t.1,t.2.1) (restore (t.1,t.2.2))

def regions (p : Cluster.Input) : Run Triple :=
  Near.Fixed.both Cluster.setup (Near.Fixed.both Cluster.setup Cluster.setup) p

def assemble (p : Raw × Array Tree.Node) : Run Prepared :=
  let q := regions (p.1.2.1.1,p.1.1)
  (((p.1.2.1,p.2),q.1),q.2)

def stage (p : Raw) : Run Prepared := Cost.bind (traversalMap p) assemble

theorem traversal_checked : Checked Bit traversalMap := by
  have mv : Move Bit (fun z : Array Tree.Row × Outer.Board × Array Tree.Node =>
      (z.2.1,z.1,z.2.2)) := by certify_cost
  have out : Move Bit (fun z : Outer.Board × Source × Array Tree.Node =>
      ((z.2.1.1,z.1),z.2.2)) := by certify_cost
  exact .pipe (.frame Tree.checkedIndex) (.output (.input mv (.frame checkedRestore)) out)

theorem regions_checked : Checked Bit (fun p => keep p (regions p)) :=
  Near.Fixed.checkedBoth Cluster.checkedSetup
    (Near.Fixed.checkedBoth Cluster.checkedSetup Cluster.checkedSetup)

theorem assemble_checked : Checked Bit assemble := by
  have mv : Move Bit (fun z : Raw × Array Tree.Node =>
      ((z.1.2.1,z.2),z.1.2.1.1,z.1.1)) := by certify_cost
  have op : Checked Bit regions := .output regions_checked .snd
  have built := Checked.input mv (Checked.frame op)
  exact built

theorem stage_checked : Checked Bit stage := .pipe traversal_checked assemble_checked

end GMP.Terrain
