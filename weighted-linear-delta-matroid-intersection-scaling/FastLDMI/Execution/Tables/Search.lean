import FastLDMI.Execution.Tables.Tile

/-! # Both finite search specializations and every table in their level lists -/

open Matrix Finset LDMI
namespace FastLDMI.CheckedTables
open Global Global.Concrete UniformCost
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Audit.MatrixLoops
open Audit.Coefficients (fee)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3800
set_option maxHeartbeats 310000

def Region (r j : ℕ) (p : Curve.PairSeed) (C : ℕ) : Prop :=
  Tile p.columns (240*r) (240*r-14*j) (120*r+3*j)
    (240*r+(240*r-14*j)+3*j) C ∧
  Tile p.pointers (240*r-6*j) (240*r-10*j) (120*r+3*j)
    ((240*r-6*j)+(240*r-10*j)+3*j) C

def WideTables (p : Wide.Blueprint) : Prop :=
  ∃ C, Package p.kit C ∧ ∀ j, Region p.steps j.val (p.menu j) C

def SparseTables (k : Format.Kit) (s : MM.Seed) : Prop :=
  ∃ C, Package k C ∧ Tile s (12*k.depth) (3*k.depth) (6*k.depth) (18*k.depth) C

def Search (r : Regular) : Prop :=
  WideTables r.wide ∧ SparseTables r.kit r.seed

theorem search {p : Wide.Blueprint} {k : Format.Kit} {s : MM.Seed} {C L D F : ℕ}
    (a : Wide.Blueprint.Valid p C L) (b : Epoch.Schedule.Supply k s D F) :
    Search ⟨p,k,s⟩ := by
  obtain ⟨t,v,u⟩ := b.multiply
  exact ⟨⟨C,package a.global,fun j =>
      ⟨tile (a.localTiles j).columns,tile (a.localTiles j).pointers⟩⟩,
    ⟨D,package b.valid,tile (Curve.Verified.mono v (by omega))⟩⟩

end
end FastLDMI.CheckedTables
