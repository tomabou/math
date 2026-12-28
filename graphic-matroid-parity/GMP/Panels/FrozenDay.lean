import GMP.Panels.FrozenTree

/-!
# Deadlines after contracting zero weight cuts
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}

theorem node (hi : i < h.family.size) :
    h.prices.nodeTime (h.members i) = (h.day i : ℤ) := by
  have eq : h.prices.nodeTime (h.members i) = h.raw.nodeTime (h.members i) := by
    unfold Chart.nodeTime prices
    simp only [Chart.positivePart]
    rw [sum_filter_of_ne]
    intro H m ne
    have pos : 0 ≤ ((config G.matrix s).frozen t k).weight H := h.clock.nonnegative _ m
    split at ne <;> omega
  rw [eq,members,h.clock.node _ (h.frame.date.member hi)]
  change (2*(t.tick (h.family.row i).members : ℤ)+1) = _
  rw [day,(h.frame.date.records _ hi).1]
  push_cast
  rfl

theorem earlier (hi : h.family.keep k i) (mj : j ∈ h.children i) : h.day j < h.day i := by
  obtain ⟨hj,p⟩ := h.mem_children.mp mj
  have eq := p.time (h.pos hj)
  rw [h.node hj.1,h.node hi.1] at eq
  have pos : 0 < h.prices.weight (h.members j) := (mem_filter.mp (h.pos hj)).2
  omega

theorem at_day (hi : h.family.keep k i) (mx : x ∈ h.members i) (my : y ∈ h.members i)
    (sep : ∀ j ∈ h.children i, x ∈ h.members j → y ∉ h.members j) :
    h.prices.deadline x y = h.day i := by
  have lca : h.prices.LCA x y (h.members i) := by
    refine ⟨h.pos hi,mx,my,?_⟩
    intro K m a b
    rcases h.laminar _ (h.pos hi) _ m x mx a with l|r
    · exact l
    by_contra no
    obtain ⟨j,hj,e⟩ := (h.frame.date.range_pos _).mp m
    change h.members j = K at e
    subst K
    obtain ⟨u,mem,sub⟩ := h.child_of hi hj ⟨r,no⟩
    exact sep _ mem (sub a) (sub b)
  exact lca.time.trans (h.node hi.1)

theorem at_root (hi : h.Outer i) (mx : x ∈ h.members i) (my : y ∉ h.members i) :
    h.prices.deadline x y = 2*(k:ℤ)+1 := by
  apply Chart.root_deadline
  rintro K m ⟨a,b⟩
  obtain ⟨j,hj,e⟩ := (h.frame.date.range_pos _).mp m
  change h.members j = K at e
  subst K
  rcases h.laminar _ (h.pos hi.1) _ (h.pos hj) x mx a with l|r
  · have eq := h.frame.date.maximal hi.1.1 (h.top hi) (config G.matrix s) k
      _ (h.frame.date.member hj.1) l
    change h.members i = h.members j at eq
    exact my (eq.symm ▸ b)
  · exact my (r b)

theorem stage (hi : h.family.keep k i) (mx : x ∈ h.members i) (my : y ∈ h.members i)
    (sep : ∀ j ∈ h.children i, x ∈ h.members j → y ∉ h.members j) :
    h.prices.slack (x,y) = (h.level x : ℤ) + h.level y - h.day i := by
  rw [Chart.slack,h.price_level,h.price_level,h.at_day hi mx my sep]

end GMP.Panels.FrozenChart
