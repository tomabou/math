import GMP.Panels.GlyphTrace

/-!
# Times seen by incident dummy tips

For an exposed tip, all its neighbors inside a positive cut have
the complementary time. The argument also handles chains of raw
cuts registered in the same round.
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

include h

theorem guarded : Guarded t := by
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  exact Guarded.trace (Reverse.setup_bank (Nat.le_add_right _ _)) tr

theorem member_known (hi : i < h.family.size) (mx : x ∈ h.members i) :
    t.known x = true := by
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  have data := (Reverse.setup_bank (Nat.le_add_right _ _)).census tr
  have cut := h.frame.date.member hi
  by_contra bad
  have root := data.1 _ (h.frame.date.covered _ cut x mx) (Bool.eq_false_iff.mpr bad)
  exact h.stamps.outside _ cut x (List.mem_toFinset.mpr root) mx

theorem monotone_day (hi : i < h.family.size) (hj : j < h.family.size)
    (sub : h.members j ⊆ h.members i) : h.day j ≤ h.day i := by
  have le : h.prices.nodeTime (h.members j) ≤ h.prices.nodeTime (h.members i) := by
    rw [Chart.nodeTime,Chart.nodeTime]
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (by decide)
    apply sum_le_sum
    intro K m
    have w : 0 < h.prices.weight K := (mem_filter.mp m).2
    by_cases l : h.members i ⊆ K
    · rw [ite_eq_left l, ite_eq_left (sub.trans l)]
    · rw [ite_eq_right l]
      split <;> omega
  rw [h.node hj,h.node hi] at le
  omega

theorem splitting (hi : i < h.family.size) (me : e ∈ t.dummy) (m : e.1 ∈ h.members i) :
    ∃ j, j < h.family.size ∧ h.members j ⊆ h.members i ∧ e = (h.tip j,h.bud j) := by
  have claim {j : ℕ} (hj : j < h.family.size) (l : e.1 ∈ h.members j)
      (r : e.2 ∉ h.members j) : e = (h.tip j,h.bud j) := by
    by_contra ne
    exact r ((h.paired hj me ne).mp l)
  by_cases inside : e.2 ∈ h.members i
  · obtain ⟨K,cut,l,r⟩ := h.guarded.attached _ me
    obtain ⟨j,hj,rfl⟩ := (h.frame.date.range K).mp cut
    have sub := (h.clock.laminar _ cut _ (h.frame.date.member hi) _ l m).resolve_right
      (fun p => r (p inside))
    exact ⟨j,hj,sub,claim hj l r⟩
  · exact ⟨i,hi,Subset.rfl,claim hi m inside⟩

theorem complementary (hi : h.family.keep k i) (me : e ∈ t.dummy)
    (here : h.exposedHere i e.1) (mx : x ∈ h.members i) (hit : Adj t.A e.1 x) :
    h.level e.1 + h.level x = h.day i := by
  have sep : ∀ j ∈ h.children i, e.1 ∈ h.members j → x ∉ h.members j :=
    fun j m u => (here.2 j m u).elim
  by_cases b : x = e.2
  · subst x
    have z := (h.admissible (empty_subset _) ∅).dummy_levels _ me
    rw [h.stage hi here.1 mx sep] at z
    omega
  have nonneg : 0 ≤ h.prices.slack (e.1,x) := by
    rcases hit with l|r
    · exact h.feasible' _ _ l
    · have ge := h.feasible' _ _ r
      rw [h.stage hi mx here.1 (fun _ m b a => here.2 _ m a)] at ge
      rw [h.stage hi here.1 mx sep]
      omega
  rw [h.stage hi here.1 mx sep] at nonneg
  obtain ⟨j,hj,sub,rfl⟩ := h.splitting hi.1 me here.1
  have l := (h.walls.fence _ (h.frame.date.member hj) _ me (h.split hj).2.1 x hit).resolve_right b
  have le : h.level x + h.level (h.tip j) ≤ h.day j := (h.range hj l).2.2
  have lt := h.monotone_day hi.1 hj sub
  dsimp only at nonneg ⊢
  omega

end GMP.Panels.FrozenChart
