import GMP.Panels.FrozenGuard

/-!
# Cancellation on the direct positions of a shell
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

noncomputable def directPart (i : ℕ) (Q : UMP.Selection m) (x : Node n m) : Bit :=
  if h.exposedHere i x then h.projected i Q x else 0

theorem direct_nonzero (nz : h.directPart i Q x ≠ 0) :
    h.exposedHere i x ∧ h.projected i Q x ≠ 0 := by
  simpa [directPart] using nz

theorem direct_null (hi : h.family.keep k i) (me : e ∈ t.dummy)
    (here : h.exposedHere i e.1) (Q : UMP.Selection m) :
    ∑ x, Physical.bit t.A e.1 x * h.directPart i Q x = 0 := by
  by_cases align : h.level e.1 + h.target i Q = h.day i
  · have z : e.1 ∈ h.zone i Q :=
      mem_inter.mpr ⟨here.1,h.surface_dummy ⟨e,me,Or.inl rfl⟩⟩
    rw [← h.null _ z]
    apply sum_congr rfl
    intro x _
    by_cases hit : Adj t.A e.1 x
    · by_cases mx : x ∈ h.members i
      · have level := h.complementary hi me here mx hit
        have eq : h.level x = h.target i Q := by omega
        have direct : h.exposedHere i x := by
          refine ⟨mx,fun j m a => here.2 j m ?_⟩
          exact h.guarded.closed _ me _ (h.frame.date.member (h.mem_children.mp m).1.1) _ a hit
        rw [directPart,ite_eq_left direct,projected,ite_eq_left eq]
      · have zero : h.weight i Q x = 0 := by
          by_contra nz
          exact mx (mem_inter.mp (Pf.exposed nz).1).1
        have off : ¬h.exposedHere i x := fun h => mx h.1
        rw [zero,directPart,ite_eq_right off]
    · rw [Physical.zero hit,zero_mul,zero_mul]
  · apply sum_eq_zero
    intro x _
    by_cases hit : Adj t.A e.1 x
    · apply mul_eq_zero_of_right
      by_contra nz
      obtain ⟨direct,p⟩ := h.direct_nonzero nz
      exact align ((h.projection p).1 ▸ h.complementary hi me here direct.1 hit)
    · rw [Physical.zero hit,zero_mul]

theorem direct_cross (hi : h.family.keep k i) (me : e ∈ t.dummy)
    (nz : ∑ x, Physical.bit t.A e.1 x * h.directPart i Q x ≠ 0) :
    e.2 ∈ h.tokens i Q := by
  obtain ⟨x,_,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨a,d⟩ := mul_ne_zero_iff.mp ne
  obtain ⟨here,p⟩ := h.direct_nonzero d
  have edge : Adj t.A e.1 x := of_not_not (fun no => a (Physical.zero no))
  have m := h.guarded.closed _ me _ (h.frame.date.member hi.1) _ here.1 edge
  have no : ¬∀ j ∈ h.children i, e.1 ∉ h.members j :=
    fun all => nz (h.direct_null hi me ⟨m,all⟩ Q)
  push Not at no
  obtain ⟨j,mj,mem⟩ := no
  have hj := (h.mem_children.mp mj).1
  have r := (h.outside_tip hj mem (here.2 j mj) edge ⟨e,me,rfl⟩).2
  have eq := (h.walls.fence _ (h.frame.date.member hj.1) _ me mem x edge).resolve_left (here.2 _ mj)
  rw [← eq,r]
  exact h.bud_token hi mj (r ▸ p)

end GMP.Panels.FrozenChart
