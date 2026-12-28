import GMP.Panels.FrozenZone

/-!
# The missing names form complete auxiliary pairs
-/

namespace GMP.Panels.FrozenChart.Arm

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {x : Node n m}
  {q : List (Node n m)} (p : h.Arm i x q)
  {e : Node n m × Node n m}

include p

theorem label : t.labeled x = true := GMP.Search.Change.listed_label h.ok p.scan

theorem occurs {z : Node n m} (nz : z ≠ h.bud i) :
    z ∈ q ↔ z ∈ t.path x ∧ z ∉ h.stem i := by
  rw [p.eq]
  constructor
  · intro mz
    exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ mz),
      fun m => p.outside _ m (p.inside _ mz)⟩
  · rintro ⟨m,no⟩
    exact (List.mem_cons.mp ((List.mem_append.mp m).resolve_left no)).resolve_left nz

theorem real {j : Fin m} {b} :
    (.inl (j,b) : Node n m) ∈ q ↔ j ∈ h.active i x := by
  rw [p.occurs (h.vertex_not_bud p.start j b),h.active_eq p.start p.member,mem_sdiff,
    h.path_mem p.label b,front,h.path_mem (h.parent_label p.start) b]
  rfl

theorem included : q.toFinset ⊆ h.zone i (h.active i x) := by
  intro z m
  have mz := List.mem_toFinset.mp m
  have mx := p.inside _ mz
  refine mem_inter.mpr ⟨mx,?_⟩
  rcases h.census p.start.1.1 mx with ⟨j,b,rfl⟩|d
  · exact h.surface_real.mpr (p.real.mp mz)
  · exact h.surface_dummy d

theorem only (z) (mz : z ∈ h.zone i (h.active i x) \ q.toFinset) :
    OnDummy t z := by
  obtain ⟨m,off⟩ := mem_sdiff.mp mz
  rcases h.surface_iff.mp (mem_inter.mp m).2 with ⟨j,mj,b,rfl⟩|d
  · exact (off (List.mem_toFinset.mpr (p.real.mpr mj))).elim
  · exact d

theorem away (me : e ∈ t.dummy) (mz : e.1 ∈ h.zone i (h.active i x) \ q.toFinset) :
    ∀ z ∈ h.bud i :: q, ¬Adj t.A e.1 z := by
  have ne := h.no_tip_bud me (h.split p.start.1.1).1
  intro z mem adj
  have hit := (List.mem_cons.mp (p.shield _ me z mem adj)).resolve_left ne
  exact (mem_sdiff.mp mz).2 (List.mem_toFinset.mpr hit)

theorem both (me : e ∈ t.dummy) :
    e.1 ∈ h.zone i (h.active i x) \ q.toFinset ↔
      e.2 ∈ h.zone i (h.active i x) \ q.toFinset := by
  by_cases diff : e = (h.tip i,h.bud i)
  · subst e
    apply iff_of_false
    · exact fun mz => p.away me mz _ List.mem_cons_self (h.walls.own _ me)
    · exact fun mz => (h.split p.start.1.1).2.2 (mem_inter.mp (mem_sdiff.mp mz).1).1
  have ne := h.no_tip_bud me (h.split p.start.1.1).1
  have nb : e.2 ≠ h.bud i := fun eq =>
    diff (h.walls.unique _ me _ (h.split p.start.1.1).1 eq)
  rw [mem_sdiff,mem_sdiff,h.zone_dummy ⟨_,me,Or.inl rfl⟩,h.zone_dummy ⟨_,me,Or.inr rfl⟩,
    h.paired p.start.1.1 me diff,List.mem_toFinset,List.mem_toFinset,p.occurs ne,p.occurs nb,
    h.path_aux p.label me,stem,h.path_aux (h.parent_label p.start) me]

end GMP.Panels.FrozenChart.Arm
