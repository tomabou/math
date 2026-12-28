import GMP.Dawn.Machine
import GMP.Dated.Machine
import GMP.Tiered.Machine

/-!
# Distributing the three cluster stores

Two stores are consumed by the two orientations. The third remains
available to the exact physical contact routine. Both orientations
give back the base, the pivot origin and the plugs.
-/

namespace GMP.Daybreak

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

abbrev Pair := Tiered.Package × Tiered.Package

abbrev Station (W : Type) :=
  Shelf.Prepared W × Pair × Near.Contact.Base × Cluster.Store × Plugs.Store

abbrev Untouched (F : Thick.Device W Data) := Shelf.Prepared W × Cluster.Store ×
  Near.Registry.Header × Near.Registry.Tools × Vault.Loaded F

def split (F : Thick.Device W Data) (x : Dawn.Result F) : Untouched F × Tiered.Input :=
  let g := x.2.1
  let p := x.2.2
  ((x.1,g.2.2.2.1,p.2.1,(g.2.2.2.2,p.2.2.1),p.2.2.2.2.2),
    g.1,g.2.1,g.2.2.1,p.1,p.2.2.2.1,p.2.2.2.2.1)

def register (F : Thick.Device W Data) (x : Untouched F × Tiered.Result) :
    Station W × Dated.Input F :=
  let y := x.2.2
  ((x.1.1,x.2.1,y.1,x.1.2.1,y.2.2),x.1.2.2.1,x.1.2.2.2.1,y.2.1,x.1.2.2.2.2)

def tables (F : Thick.Device W Data) (x : Dawn.Result F) :
    Run (Station W × Dated.Input F) :=
  let z := frame Tiered.prepare (split F x)
  (register F z.1,z.2)

theorem split_move (F : Thick.Device W Data) : Move Bit (split F) := by
  unfold split
  certify_cost

theorem register_move (F : Thick.Device W Data) : Move Bit (register F) := by
  unfold register
  certify_cost

theorem tables_checked (F : Thick.Device W Data) : Checked Bit (tables F) :=
  .output (.input (split_move F) (.frame Tiered.prepare_checked)) (register_move F)

variable {F : Thick.Device W Data} {u : Near.Contact.Base} {cs : Cluster.Store}
  {o : Near.Pivots.Origin} {U : Plugs.Store} {k cap : ℕ} {pair : Pair}

theorem tables_eq (ready : (Tiered.prepare (u,cs,cs,(k,cap),o,U)).1 = (pair,u,o,U))
    (F : Thick.Device W Data) (s : Shelf.Prepared W) (head : Near.Registry.Header)
    (tools : Near.Registry.Tools) (loaded : Vault.Loaded F) :
    tables F (s,(u,cs,cs,cs,tools.1),(k,cap),head,tools.2,o,U,loaded) =
      (((s,pair,u,cs,U),head,tools,o,loaded),(Tiered.prepare (u,cs,cs,(k,cap),o,U)).2) := by
  simp only [tables,split,register,frame,ready]

end GMP.Daybreak
