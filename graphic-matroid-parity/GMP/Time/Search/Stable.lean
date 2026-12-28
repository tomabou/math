import GMP.Time.Search.OldWeights
import GMP.Time.Search.Frozen

/-!
# The two snapshots at a hit

On labelled endpoints in distinct final blocks, both numerical
dictionaries return the final contact bit. The old cut forest
restricted to positive weights is exactly the final positive forest.
Equalities about graphs are proved from the common input and the
synchronous scan, so this result applies also to separate prefix runs.
-/

namespace GMP.Search.FinalRound

open GMP.Graphic UMP.HI Names Ordered.Input

variable {n m k j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {x y : Node n m} {t u : State (Node n m) Bit} {a b : Frozen.Archive}

structure Stable (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (u t : State (Node n m) Bit) (j : ℕ) (a b : Frozen.Archive) : Prop where
  edits : Edits G.matrix s j u t
  cuts : Extension u t j
  same : ((config G.matrix s).frozen t j).positivePart.cuts =
    ((config G.matrix s).frozen u j).positivePart.cuts
  weight : ∀ ⦃H⦄, H ∈ u.cuts →
    ((config G.matrix s).frozen t j).weight H = ((config G.matrix s).frozen u j).weight H
  visible : ∀ ⦃v w⦄, u.labeled v = true → u.labeled w = true → t.block v ≠ t.block w →
    (Probe.lookup (a.witness,num v,num w)).1 = Physical.bit t.A v w ∧
    (Probe.lookup (b.witness,num v,num w)).1 = Physical.bit t.A v w

theorem stable (old : Frozen.Snapshot G s u j a) (new : Frozen.Snapshot G s t j b)
    (done : (Reverse.execute G.matrix s (2*m+n) j).1 = .done u)
    (hit : (Reverse.execute G.matrix s (2*m+n) k).1 = .hit t j x y) :
    Stable G s u t j a b := by
  have e := suffix old.hs done hit
  have past : Covered u := old.frame.date.covered
  have ext := e.extension past new.ok
  have clk : Extension.Timed (config G.matrix s) u j := old.frame.date.clock
  have fin : Extension.Timed (config G.matrix s) t j := new.frame.date.clock
  refine ⟨e,ext,ext.positive past clk fin,fun _ h => ext.equal past clk fin h,?_⟩
  intro v w lv lw sep
  refine ⟨?_, new.visible _ _ sep⟩
  obtain ⟨f,g⟩ := e.carry old.physical
  change (Probe.lookup ((a.rows,a.codes),num v,num w)).1 = _
  rw [Probe.lookup_val old.chart old.hs old.stores,← g.fixed v lv,← g.fixed w lw]
  exact g.chart.sound sep

end GMP.Search.FinalRound
