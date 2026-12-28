import GMP.Terrain.Markers
import GMP.Terrain.Installed

/-!
# Geometric setup with three independent cluster stores
-/

namespace GMP.Terrain

open GMP.Cost GMP.Panels

variable {W : Type}

abbrev Result := Near.Contact.Base × Cluster.Store × Cluster.Store × Cluster.Store × Near.Markers.Table

def combine (z : Prepared × Shelf.Office W × Near.Markers.Table) : Shelf.Office W × Result :=
  (z.2.1,z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.2.2)

def finish (z : Shelf.Office W × Prepared) : Run (Shelf.Office W × Result) :=
  let y := frame mark (z.2,z.1)
  (combine y.1,y.2)

def prepare (z : Shelf.Office W) : Run (Shelf.Office W × Result) :=
  Cost.bind (copy z) fun p => Cost.bind (frame stage p) finish

theorem combine_move : Move Bit (combine (W := W)) := by
  unfold combine
  certify_cost

theorem finish_checked : Checked Bit (finish (W := W)) :=
  .output (.input .swap (.frame mark_checked)) combine_move

theorem prepare_checked : Checked Bit (prepare (W := W)) :=
  .pipe copy_checked (.pipe (.frame stage_checked) finish_checked)

end GMP.Terrain
