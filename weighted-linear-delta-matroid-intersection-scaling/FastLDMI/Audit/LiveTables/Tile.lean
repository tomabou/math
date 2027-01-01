import FastLDMI.Audit.LiveTables.Family
import FastLDMI.Execution.Tables.Tile

/-! Search table limits transfer for each level and the same integer constant. -/

namespace FastLDMI.Audit.LiveTables
open Global Global.Concrete UniformCost
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar
open MM.Schur (Rect Sq)
open Coefficients (fee)
noncomputable section

variable {s : MM.Seed} {a b c t C : ℕ}

/-- Tile dimensions are powers of a run-time index. This interface
checks the selected tables in the search routines. -/
def Tile (s : MM.Seed) (a b c t C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] {N m n k : ℕ}, 0 < N → m ≤ N^a → n ≤ N^b → k ≤ N^c →
    ∀ (X : Rect F m k) (Y : Rect F k n),
      let v := LiveMM.multiply s N X Y
      v = s.run N X Y ∧ Matrix.of v.value = X * Y ∧
      fee s.tables < v.cost ∧ v.cost ≤ C * N^(t+1)

theorem tile (h : CheckedTables.Tile s a b c t C) : Tile s a b c t C := by
  intro F _ N m n k p u v w X Y
  simpa only [LiveMM.multiply_exact,MatrixLoops.multiply_exact] using h F p u v w X Y

def Pair (g : Curve.Shape) (p : Curve.PairSeed) (C : ℕ) : Prop :=
  Tile p.columns g.full g.pull g.half g.columnPrice C ∧
  Tile p.pointers g.scan g.batch g.half g.checkPrice C

structure Package (k : Format.Kit) (C : ℕ) : Prop where
  core : Family k.kernels
  localTables : ∀ i, Pair (Curve.atLevel k.pos i) (k.menu i) C

theorem package {k : Format.Kit} (h : CheckedTables.Package k C) : Package k C :=
  ⟨family h.core,fun i => ⟨tile (h.localTables i).1,tile (h.localTables i).2⟩⟩

end
end FastLDMI.Audit.LiveTables
