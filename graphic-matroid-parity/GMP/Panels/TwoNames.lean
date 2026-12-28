import GMP.Panels.LiftSplit

/-!
# The two-unit bound in the original dictionary

No auxiliary name is retained. The bound applies to any selection,
since a nonzero top coefficient itself supplies a tight witness.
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
  {f : Node n m × Node n m → Node n m} {v : Node n m}

theorem bound_names (w : h.Witness i Q)
    (c : Charted (config G.matrix s) t h.code f) : (h.names i Q).card ≤ 2 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases rec : ∃ j ∈ h.children i, h.reaches i Q j
    · obtain ⟨j,m,r⟩ := rec
      obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
      have le := ih j (h.before w.keep m) (w.descend hj sub.1)
      apply le_trans (card_le_card _) le
      intro v mv
      have nz := h.mem_names.mp mv
      rw [h.from_child w c m r] at nz
      exact h.mem_names.mpr (mul_ne_zero_iff.mp nz).1
    · push Not at rec
      exact (card_le_card (h.all_direct w.keep c rec)).trans (card_image_le.trans w.two)

theorem contributing (mv : v ∈ h.names i Q) :
    ∃ x, h.projected i Q x ≠ 0 ∧ Physical.Uses (h.code x) v := by
  obtain ⟨x,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show
      ∑ x, h.projected i Q x * glyph (h.code x) v ≠ 0 from h.mem_names.mp mv)
  obtain ⟨p,g⟩ := mul_ne_zero_iff.mp nz
  refine ⟨x,p,?_⟩
  by_contra none
  simp [glyph,(not_or.mp none).1,(not_or.mp none).2] at g

theorem name_real (hi : h.family.keep k i) (mv : v ∈ h.names i Q) :
    (config G.matrix s).real v = true := by
  obtain ⟨x,p,u⟩ := h.contributing mv
  exact h.physical.origin _ (h.member_known hi.1 (mem_inter.mp (h.projection p).2.1).1) _ u

theorem two_units (run : Change.Lineage G.matrix s t h.code)
    (hi : h.family.keep k i) (Q : UMP.Selection m) : (h.names i Q).card ≤ 2 := by
  by_cases ne : (h.names i Q).Nonempty
  · obtain ⟨_,m⟩ := ne
    obtain ⟨x,nz,_⟩ := h.contributing m
    obtain ⟨_,c⟩ := Charted.trace run
    exact h.bound_names (h.witness hi nz) c
  · simp [not_nonempty_iff_eq_empty.mp ne]

end GMP.Panels.FrozenChart
