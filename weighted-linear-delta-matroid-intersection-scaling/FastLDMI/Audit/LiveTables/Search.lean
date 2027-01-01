import FastLDMI.Audit.LiveTables.Tile
import FastLDMI.Execution.Tables.Search

/-! The same wide and sparse blueprints, including every level and each extra seed. -/

namespace FastLDMI.Audit.LiveTables
open Global Global.Concrete UniformCost
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar
open MM.Schur (Rect Sq)
open Coefficients (fee)
noncomputable section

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

theorem wide {p : Wide.Blueprint} (h : CheckedTables.WideTables p) : WideTables p := by
  obtain ⟨C,v,w⟩ := h
  exact ⟨C,package v,fun j => ⟨tile (w j).1,tile (w j).2⟩⟩

theorem sparse {k : Format.Kit} {s : MM.Seed} (h : CheckedTables.SparseTables k s) :
    SparseTables k s := by
  obtain ⟨C,v,w⟩ := h
  exact ⟨C,package v,tile w⟩

theorem search {r : Regular} (h : CheckedTables.Search r) : Search r :=
  ⟨wide h.1,sparse h.2⟩

end
end FastLDMI.Audit.LiveTables
