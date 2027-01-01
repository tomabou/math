import FastLDMI.Execution.Tables.Core

/-! # Scalar table conversion inside search -/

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

open MM.Schur (Rect)
variable {s : MM.Seed} {a b c t C : ℕ}

/-- Tile dimensions are powers of a run-time index. This interface
checks the selected tables in the search routines. -/
def Tile (s : MM.Seed) (a b c t C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] {N m n k : ℕ}, 0 < N → m ≤ N^a → n ≤ N^b → k ≤ N^c →
    ∀ (X : Rect F m k) (Y : Rect F k n),
      let v := multiply s N X Y
      v = s.run N X Y ∧ Matrix.of v.value = X * Y ∧
      fee s.tables < v.cost ∧ v.cost ≤ C * N^(t+1)

theorem tile (h : Curve.Verified s a b c t C) : Tile s a b c t C := by
  intro F _ N m n k p u v w X Y
  obtain ⟨d,e⟩ := h p u v w X Y
  dsimp only
  rw [multiply_exact]
  refine ⟨rfl,?_,seed_paid s N X Y,e⟩
  rw [d]
  ext i j
  rw [Matrix.mul_apply]
  rfl

def Pair (g : Curve.Shape) (p : Curve.PairSeed) (C : ℕ) : Prop :=
  Tile p.columns g.full g.pull g.half g.columnPrice C ∧
  Tile p.pointers g.scan g.batch g.half g.checkPrice C

structure Package (k : Format.Kit) (C : ℕ) : Prop where
  core : Family k.kernels
  localTables : ∀ i, Pair (Curve.atLevel k.pos i) (k.menu i) C

theorem package {k : Format.Kit} {L : ℕ} (h : k.Valid C L) : Package k C := by
  obtain ⟨_,_,_,_,d,_⟩ := h.rates.core.bounds
  exact ⟨family d,fun i => ⟨tile (h.rates.tiles i).columns,tile (h.rates.tiles i).pointers⟩⟩

end
end FastLDMI.CheckedTables
