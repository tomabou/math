import GMP.Panels.ReverseIsolation

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

theorem force_bud (hi : h.family.keep k i) (empty : h.tokens i Q = ∅)
    (nz : h.directPart i Q x ≠ 0) (nt : ¬h.isTip x) :
    ∃ e ∈ t.dummy, x = e.2 ∧ h.exposedHere i e.1 := by
  obtain ⟨here,p⟩ := h.direct_nonzero nz
  rcases h.census hi.1 here.1 with ⟨u,b,rfl⟩|⟨e,me,l|rfl⟩
  · have m := h.real_token hi here p
    simp [empty] at m
  · exact (nt ⟨e,me,l⟩).elim
  · have edge := h.walls.own _ me
    refine ⟨e,me,rfl,h.guarded.closed _ me _ (h.frame.date.member hi.1) _ here.1 edge,?_⟩
    intro j mj mem
    have hj := (h.mem_children.mp mj).1
    have eq := (h.outside_tip hj mem (here.2 j mj) edge ⟨e,me,rfl⟩).2
    have m := h.bud_token hi mj (eq ▸ p)
    simp [empty] at m

theorem direct_tip (hi : h.family.keep k i) (empty : h.tokens i Q = ∅)
    (nz : h.directPart i Q x ≠ 0) : h.isTip x := by
  by_contra nt
  obtain ⟨e,me,rfl,here⟩ := h.force_bud hi empty nz nt
  obtain ⟨ps,log⟩ := h.log
  have bi := (history_core _ h.ok).bi
  refine no_dummy_cycle bi log (fun e => h.directPart i Q e.2 ≠ 0 ∧ h.exposedHere i e.1)
    ?_ me ⟨nz,here⟩
  rintro u mu ⟨d,ins⟩
  have zero := h.direct_null hi mu ins Q
  have different : ∃ x, x ≠ u.2 ∧ Physical.bit t.A u.1 x * h.directPart i Q x ≠ 0 := by
    by_contra none
    push Not at none
    rw [sum_eq_single_of_mem u.2 (mem_univ _) (fun x _ ne => none x ne),
      Pf.bit_one (h.walls.own _ mu), one_mul] at zero
    exact d zero
  obtain ⟨x,ne,hit⟩ := different
  obtain ⟨a,w⟩ := mul_ne_zero_iff.mp hit
  have adj : Adj t.A u.1 x := of_not_not (fun no => a (Physical.zero no))
  have noTip : ¬h.isTip x := by
    rintro ⟨v,mv,rfl⟩
    exact h.walls.separate u mu v mv adj
  obtain ⟨v,mv,rfl,pos⟩ := h.force_bud hi empty w noTip
  exact ⟨v,mv,⟨w,pos⟩,ne,adj⟩

theorem occupied (hi : h.family.keep k i) (nz : h.projected i Q x ≠ 0)
    (nt : ¬h.isTip x) : h.used Q i := by
  by_contra off
  obtain ⟨_,mx,w⟩ := h.projection nz
  obtain ⟨M,on⟩ := (Pf.exposed w).2
  exact nt (h.empty_tip hi off mx on)

theorem propagate (hi : h.family.keep k i) (hj : h.family.keep k j)
    (sub : h.members j ⊆ h.members i)
    (nz : h.projected i Q x ≠ 0) (mx : x ∈ h.members j) :
    h.projected j Q x ≠ 0 := by
  have eq := h.inherited hi hj sub mx nz
  rw [h.project_child hi hj sub mx eq] at nz
  exact (mul_ne_zero_iff.mp nz).1

theorem occupied_child (hi : h.family.keep k i)
    (nz : h.projected i Q x ≠ 0) (nt : ¬h.isTip x)
    (m : j ∈ h.children i) (r : h.reaches i Q j) : x ∈ h.members j := by
  obtain ⟨empty,uniq⟩ := (h.witness hi nz).saturated m r
  by_cases some : ∃ u ∈ h.children i, x ∈ h.members u
  · obtain ⟨u,mu,mx⟩ := some
    obtain ⟨hu,sub,_⟩ := h.mem_children.mp mu
    have p := h.propagate hi hu sub.1 nz mx
    have eq := uniq _ mu ⟨h.occupied hu p nt,h.inherited hi hu sub.1 mx nz⟩
    exact eq ▸ mx
  · push Not at some
    have direct : h.exposedHere i x := ⟨(mem_inter.mp (h.projection nz).2.1).1,some⟩
    exact (nt (h.direct_tip hi empty (by rw [directPart,ite_eq_left direct]; exact nz))).elim

end GMP.Panels.FrozenChart
