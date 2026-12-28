import GMP.Panels.PfTransport

/-!
# The graded inter-block table on contracted assignments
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
  {W : Finset (Node n m)}

def grid : State (Node n m) Bit := { t with
  A := fun x y => if h.level x + h.level y = 2*k+1 ∧ t.block x ≠ t.block y then t.A x y else 0 }

theorem listed_grid : h.grid.A x y ≠ 0 ↔ h.level x + h.level y = 2*k+1 ∧
    t.block x ≠ t.block y ∧ t.A x y ≠ 0 := by simp [grid]

theorem grid_bi : Bipartite (config G.matrix s).base h.grid.A :=
  fun _ _ m => (history_core _ h.ok).bi _ _ (h.listed_grid.mp m).2.2

theorem grid_edge : Adj h.grid.A x y ↔ h.level x + h.level y = 2*k+1 ∧
    t.block x ≠ t.block y ∧ Adj t.A x y := by
  rw [Adj,h.listed_grid,h.listed_grid,add_comm (h.level y),show (t.block y ≠ t.block x) ↔ t.block x ≠ t.block y from ne_comm,Adj]
  tauto

theorem raw_outer {H : Finset (Node n m)} (m : H ∈ t.cuts) :
    ∃ i, h.Outer i ∧ H ⊆ h.members i := by
  obtain ⟨j,hj,rfl⟩ := (h.frame.date.range _).mp m
  obtain ⟨i,hi,sub,_⟩ := h.contains hj
  exact ⟨i,hi,sub⟩

theorem separate_deadline (apart : ∀ i, h.Outer i →
    x ∈ h.members i → y ∉ h.members i) :
    h.prices.deadline x y = 2*(k:ℤ)+1 := by
  apply Chart.root_deadline
  rintro H m ⟨l,r⟩
  obtain ⟨i,hi,sub⟩ := h.raw_outer (mem_filter.mp m).1
  exact apart i hi (sub l) (sub r)

theorem opposite_block (adj : Adj t.A x y) (lev : h.level x + h.level y = 2*k+1)
    (apart : ∀ i, h.Outer i → x ∈ h.members i → y ∉ h.members i)
    (l : ∀ i, h.Outer i → x ∈ h.members i → h.base i < h.level x)
    (r : ∀ i, h.Outer i → y ∈ h.members i → h.base i < h.level y) : t.block x ≠ t.block y := by
  intro same
  have bi := (history_core _ h.ok).bi
  obtain ⟨H,cut,b,_,_,mx,my⟩ := h.facts.blocks.pair x y (bi.flip adj) same
  obtain ⟨i,hi,sub⟩ := h.raw_outer cut
  rcases mx with m|rfl
  · have pos := sub m
    have eq := (h.mem_top hi).mp pos
    have bud := ((h.in_block hi).mp (same.symm.trans eq.1)).resolve_left (apart i hi pos)
    rw [bud,h.bud_level hi] at lev
    have := l i hi pos
    omega
  · rcases my with m|eq
    · have pos := sub m
      have eq := (h.mem_top hi).mp pos
      have bud := ((h.in_block hi).mp (same.trans eq.1)).resolve_left
        (fun q => apart i hi q pos)
      rw [bud,h.bud_level hi] at lev
      have := r i hi pos
      omega
    · exact bi.flip adj (congrArg _ eq.symm)

structure Spread (W : Finset (Node n m)) : Prop where
  sparse : ∀ i, h.Outer i → ∀ x ∈ W, x ∈ h.members i →
    ∀ y ∈ W, y ∈ h.members i → x = y
  high : ∀ i, h.Outer i → ∀ x ∈ W, x ∈ h.members i → h.base i < h.level x

end GMP.Panels.FrozenChart
