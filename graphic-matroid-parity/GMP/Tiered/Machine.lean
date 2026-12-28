import GMP.Near.Stage.Build

/-!
# Construction of both families of near rectangles

The cluster indices are separate copies. The base, the endpoint array,
the shell metadata and the plug table are passed from the first call to
the second. The final output retains all four of these stores.
-/

namespace GMP.Tiered

open GMP.Cost GMP.Near.Fixed GMP.Near.Engine
open GMP.Panels GMP.Panels.FrozenChart

attribute [local irreducible] Near.Stage.build


abbrev Common := Near.Contact.Base × Near.Pivots.Origin × Plugs.Store
abbrev Input := Near.Contact.Base × Cluster.Store × Cluster.Store ×
  (ℕ × ℕ) × Near.Pivots.Origin × Plugs.Store
abbrev Package := ℕ × Near.Source 4 × Near.Aggregate.Axes
abbrev Result := (Package × Package) × Common

def item (x : Batch 4) : Package := (x.cuts,x.s,x.r)

abbrev Side := (ℕ × ℕ) × Cluster.Store
abbrev Part := Side × Common

def tune (x : Part) := (x.1.1.2+2,96*(x.1.1.2+1))
def tuneCode : Formula Bit tune := by fixed_formula

def organize (x : Part × ℕ × ℕ) : (ℕ × ℕ) × Near.Stage.Input :=
  ((x.1.2.2.1.1,x.2.2),(x.1.1.1.1,x.2.1),(x.1.2.1,x.1.1.2,x.1.2.2.1.2.2),
    x.1.2.2.1.2.1,x.1.2.2.2)

def unpack (z : (ℕ × ℕ) × Near.Stage.Output) : Package × Common :=
  ((z.1.2,z.2.2),z.2.1.1,(z.1.1,z.2.1.2.2.1,z.2.1.2.1),z.2.1.2.2.2)

def group (f : Bool) (x : Part × ℕ × ℕ) : Run (Package × Common) :=
  let z := frame (Near.Stage.build f) (organize x)
  (unpack z.1,z.2)

def side (f : Bool) (x : Part) : Run (Package × Common) :=
  Cost.bind (tuneCode.run x) fun y => group f (x,y)

theorem side_checked (f : Bool) : Checked Bit (side f) := by
  have pre : Move Bit organize := by unfold organize; certify_cost
  have post : Move Bit unpack := by unfold unpack; certify_cost
  have action : Checked Bit (group f) :=
    .output (.input pre (.frame (Near.Stage.checked f))) post
  exact .bind tuneCode.check action

def divide (x : Input) : Side × Part :=
  ((x.2.2.2.1,x.2.2.1),(x.2.2.2.1,x.2.1),x.1,x.2.2.2.2)

def finish (w : Side × Package × Common) : Run Result :=
  let q := frame (side false) (w.2.1,w.1,w.2.2)
  (((q.1.1,q.1.2.1),q.1.2.2),q.2)

def prepare (x : Input) : Run Result :=
  Cost.bind (frame (side true) (divide x)) finish

attribute [local irreducible] side

theorem prepare_checked : Checked Bit prepare := by
  have pre : Move Bit divide := by unfold divide; certify_cost
  have endStep : Checked Bit finish := by
    unfold finish
    certify_cost [side_checked false]
  exact .pipe (.input pre (.frame (side_checked true))) endStep

end GMP.Tiered
