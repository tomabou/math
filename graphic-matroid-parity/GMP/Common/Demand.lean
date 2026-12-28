import GMP.Common.Candidates

/-!
# Locating the first need for a third point

A cut needed for the first time must be served by one of the two
rows selected on this day. This includes days on which the same
shell passes over several levels.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

namespace Bag

variable {h} (B : h.Bag) {d : ℕ} {r : ℕ → Node n m}

open Scene.Day
variable {ε : Bool} {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

noncomputable def demand (d : ℕ) : Finset ℕ :=
  (Finset.range h.family.size).filter fun i => ∃ J, B.Candidate d J i

theorem demand_iff : i ∈ B.demand d ↔ ∃ J, B.Candidate d J i := by
  rw [demand,mem_filter,mem_range]
  exact and_iff_right_of_imp fun ⟨_,w⟩ => w.mark.1.1

theorem empty_demand (h : FrozenChart G s t k a) (d : ℕ) : h.emptyBag.demand d = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i m
  obtain ⟨J,w⟩ := h.emptyBag.demand_iff.mp m
  exact w.used.ne' (h.empty_count _)

theorem new_candidate (w : (B.next Y).Candidate d J i) (old : i ∉ B.demand d) :
    B.height J < d := by
  by_contra! a
  obtain ⟨x,m,p⟩ := w.permit
  exact old (B.demand_iff.mpr ⟨J,w.mark,w.part,a,x,m,
    B.permits_back Y.relabel.1 (B.authorized_day Y) p⟩)

theorem step_crossed (before : B.height J < d) (after : d ≤ (B.next Y).height J) :
    ∃ i, (Y.sheet.slot i).group = .inl J ∧
      h.altitude (Y.sheet.slot i).group (Y.sheet.slot i).step = d := by
  unfold height at before after
  have bound : B.count (.inl J) < d - h.base J.val ∧
      d - h.base J.val ≤ (B.next Y).count (.inl J) := by omega
  obtain ⟨i,group,step⟩ := (B.interval Y.relabel.1).mpr bound
  exact ⟨i,group,by rw [altitude,group,step,h.peak_birth]; omega⟩

end Bag
end GMP.Panels.FrozenChart
