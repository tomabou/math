import GMP.Panels.PfCollapse

/-!
# The unused maximal blocks

Their contribution to the full determinant is one. All names in
an unused block belong to auxiliary pairs, and its split pair is
forced since it has exactly one crossing.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open scoped Classical

theorem same_top (hi : h.Outer i) (hj : h.Outer j)
    (e : h.bud i = h.bud j) : i = j :=
  h.frame.date.distinct hi.1.1 hj.1.1 (by change h.members i = h.members j; rw [(h.isBlock hi).2,(h.isBlock hj).2,e])

theorem in_block (hi : h.Outer i) : t.block x = h.bud i ↔ x ∈ h.members i ∨ x = h.bud i := by
  rw [h.mem_top hi]
  by_cases eq : x = h.bud i
  · simp [eq,(h.isBlock hi).1]
  · simp [eq]

theorem idle_dummy (hi : h.Outer i) (off : ¬h.used Q i)
    (sub : D ⊆ h.roots) (mx : x ∈ (h.support D Q).vertices)
    (eq : t.block x = h.bud i) : OnDummy t x := by
  rcases (h.in_block hi).mp eq with a|rfl
  · have m : x ∈ h.zone i Q := (h.zone_eq hi.1.1 sub).symm ▸ mem_inter.mpr ⟨a,mx⟩
    rcases h.surface_iff.mp (mem_inter.mp m).2 with ⟨p,mp,b,rfl⟩|d
    · exact (off (h.used_iff.mpr ⟨_,mem_inter.mpr ⟨mp,(h.endpoint hi.1.1 p b).mpr a⟩⟩)).elim
    exact d
  · exact ⟨_,(h.split hi.1.1).1,.inr rfl⟩

noncomputable def idle (Q : UMP.Selection m) : Finset (Node n m) :=
  univ.filter (fun x => OnDummy t x ∧ ∃ i, h.Outer i ∧ ¬h.used Q i ∧ t.block x = h.bud i)

theorem mem_idle : x ∈ h.idle Q ↔ OnDummy t x ∧
    ∃ i, h.Outer i ∧ ¬h.used Q i ∧ t.block x = h.bud i := by simp [idle]

theorem idle_sub (D : Finset (Fin n)) (Q : UMP.Selection m) :
    h.idle Q ⊆ (h.support D Q).vertices := fun _ mx =>
  mem_union_left _ (h.surface_dummy (h.mem_idle.mp mx).1)

theorem idle_both (me : e ∈ t.dummy) : e.1 ∈ h.idle Q ↔ e.2 ∈ h.idle Q := by
  have eq := (h.tips _ me).2.1 _ (h.walls.own _ me)
  rw [h.mem_idle,h.mem_idle,
    and_iff_right (show OnDummy t e.1 from ⟨e,me,.inl rfl⟩),
    and_iff_right (show OnDummy t e.2 from ⟨e,me,.inr rfl⟩),eq]

theorem idle_hidden (Q : UMP.Selection m) : Hidden t ∅ (h.idle Q) := by
  obtain ⟨ps,log⟩ := h.log
  apply Hidden.of_log log (history_core _ h.ok).bi (empty_subset _)
  · intro e me
    simp only [sdiff_empty,h.idle_both me]
  · intro z mz
    exact (h.mem_idle.mp (mem_sdiff.mp mz).1).1
  · simp

theorem idle_one (Q : UMP.Selection m) : Pf.value t (h.idle Q) = 1 :=
  Pf.one ((h.idle_hidden Q).extend ⟨_,Pf.empty⟩)
    ((h.idle_hidden Q).rigid (history_core _ h.ok).bi (.empty _))

noncomputable def activeSpace (D : Finset (Fin n)) (Q : UMP.Selection m) :=
  (h.support D Q).vertices \ h.idle Q

theorem active_piece (D : Finset (Fin n)) (Q : UMP.Selection m) :
    Pf.Piece t (h.support D Q).vertices (h.activeSpace D Q) := by
  refine ⟨sdiff_subset,?_⟩
  rw [activeSpace,Finset.sdiff_sdiff_eq_self (h.idle_sub D Q)]
  exact (h.idle_hidden Q).extend ⟨_,Pf.empty⟩

end GMP.Panels.FrozenChart
