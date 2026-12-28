import GMP.Local.Branch

/-!
# Exact value at the last occupied shell on the query path
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem at_finish (run : Change.Lineage G.matrix s t h.code)
    (lit : h.Illuminated Q) (ok : h.Adjusted i Q (h.level z) y C)
    (mz : z ∈ h.members i) (finish : h.Stops i Q z)
    {R : Focus n m} (factor : h.Factor i Q (h.level z) R) :
    h.amount z C = h.applyFocus z C R := by
  have w := (lit.lit _ ok.keep).witness
  have low := ok.low lit.lit
  have range : h.level z + h.base i ≤ h.day i := (h.range ok.keep.1 mz).2.2
  have upper : h.level z ≤ h.day i := by omega
  have part := h.amount_split run lit.lit mz ok
  change h.amount z C = h.amount z (h.edgePart i (h.level z) C) + _ at part
  rw [part]
  cases factor with
  | skip bare stop =>
    rw [h.edge_blank run z w ok.high ok.legal low bare,
      sum_eq_zero (fun j mj => h.child_absent run lit ok mz finish mj (stop j)),add_zero]
    rfl
  | single direct =>
    have blocked := (h.single_slot w ok.high upper direct).2
    rw [h.edge_single run z w ok.high ok.legal low upper direct,
      sum_eq_zero (fun j mj => h.child_absent run lit ok mz finish mj (blocked j)),add_zero]
    rfl
  | @branch j x turn read =>
    obtain ⟨bare,only⟩ := h.branch_slot w ok.high upper turn
    rw [h.edge_blank run z w ok.high ok.legal low bare,zero_add,
      sum_eq_single_of_mem j turn.1,h.child_factor run lit ok mz
        (finish _ turn.1 turn.2.1) turn read]
    · rfl
    exact fun u mu diff => h.child_absent run lit ok mz finish mu (fun p => diff (only _ p))

theorem at_descent (run : Change.Lineage G.matrix s t h.code)
    (lit : h.Illuminated Q) (ok : h.Adjusted i Q (h.level z) y C)
    (mj : j ∈ h.children i) (mz : z ∈ h.members j) (same : h.reaches i Q j) :
    h.amount z C = h.amount z (h.limitTo j C) := by
  have w := (lit.lit _ ok.keep).witness
  have inside := (h.mem_children.mp mj).2.1.1 mz
  obtain ⟨bare,stop⟩ := h.reserved w mj mz same ok.high
  have part := h.amount_split run lit.lit inside ok
  change h.amount z C = h.amount z (h.edgePart i (h.level z) C) + _ at part
  rw [part,h.edge_blank run z w ok.high ok.legal (ok.low lit.lit) bare,zero_add,
    sum_eq_single_of_mem j mj]
  exact fun u mu diff => h.child_blank run lit ok mu inside
    (fun yes => disjoint_left.mp (h.child_disjoint mu mj diff) yes mz) (stop u)

end GMP.Panels.FrozenChart
