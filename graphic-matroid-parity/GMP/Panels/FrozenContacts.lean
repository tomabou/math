import GMP.Panels.FrozenPrices

/-!
# The pre-hit source for the recorded shell contracts

Only the completed earlier search is used. This permits recording
the shell partition before any last-round zero-weight registrations.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}

open UMP.Augment UMP.Dictionary

variable {ps : List (Pivot (Node n m))}

include h

theorem initial : Completed G.matrix s h.roots := (UMP.Certified.table_spec h.hs).choose

theorem inspected : h.raw.Inspected h.date t.A := by
  obtain ⟨P,tree,_,init⟩ := Reverse.input_tracking h.hs (Nat.le_add_right _ _)
  have eq := (Reverse.metered_input h.hs (Nat.le_add_right _ n) k).1.symm.trans h.done
  rw [Reverse.chartAt_eq h.initial] at init eq
  exact (tree.feasible init (Reverse.support_padded h.initial) eq).2.1

theorem contacts (record : Log (Set.range (embed m n (2*m+n+1)))
    (chartAt G.matrix s (2*m+n)) t ps) :
    PhaseLink.Reduced.Contacts h.initial t k ps := by
  have norm := h.inspected.normalized h.clock
    (h.stamps.deletions setup_lines.toOriginals h.facts.age h.clock record.mem)
  rw [Reverse.chartAt_eq h.initial] at record
  exact ⟨⟨record,PhaseLink.Reduced.bipartite_run _ (history_core _ h.ok).bi,
    record.realizes (starts_padded h.initial) _ k,norm,h.laminar,
    fun H m => h.facts.blocks.covered H (mem_filter.mp m).1,fun _ => h.slice⟩,h.walls⟩

set_option synthInstance.maxSize 8192 in
theorem contracts :
    ∃ ps, ∃ c : PhaseLink.Reduced.Contacts h.initial t k ps,
      Face.Stair.Contracts ((PhaseLink.Reduced.ports c).matrix
        (PhaseLink.Reduced.gradedForm s h.roots t k ps))
      (PhaseLink.Reduced.groupOf s h.roots t k)
      (PhaseLink.Reduced.groupColumn s h.roots t k ps) h.initial k := by
  obtain ⟨ps,history⟩ := h.log
  exact ⟨ps,h.contacts history,(h.contacts history).contracts h.good⟩

end GMP.Panels.FrozenChart
