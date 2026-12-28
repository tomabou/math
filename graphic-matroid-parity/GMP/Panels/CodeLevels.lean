import GMP.Panels.GlyphHigher
import GMP.Panels.CodeForest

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

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}


theorem shell_deadline (hi : i < h.family.size) (mx : x ∈ h.members i) (my : y ∉ h.members i) :
    (h.day i : ℤ) ≤ h.prices.deadline x y := by
  rw [← h.node hi,Chart.nodeTime,Chart.deadline]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by decide)
  apply sum_le_sum
  intro K m
  have w : 0 < h.prices.weight K := (mem_filter.mp m).2
  by_cases both : x ∈ K ∧ y ∈ K
  · have le := (h.clock.laminar _ (h.frame.date.member hi) _ (mem_filter.mp m).1
      x mx both.1).resolve_right (fun r => my (r both.2))
    change h.members i ⊆ K at le
    simp [UMP.Frozen.inside,both,le]
  simp only [UMP.Frozen.inside,ite_eq_right both,mul_zero]
  split <;> omega

theorem along (e : Node n m × Node n m) (me : e ∈ t.dummy)
    (x : Node n m) (edge : Adj t.A e.1 x) : h.level x ≤ h.level e.2 := by
  obtain ⟨K,c,tip,bud⟩ := h.guarded.attached _ me
  obtain ⟨i,hi,rfl⟩ := (h.frame.date.range K).mp c
  rcases h.walls.fence _ c _ me tip x edge with mx|rfl
  · have eq : e = (h.tip i,h.bud i) := by
      by_contra no
      exact bud ((h.paired hi me no).mp tip)
    subst e
    have l := h.shell_deadline hi tip bud
    have z := (h.admissible (empty_subset _) ∅).dummy_levels _ me
    rw [Chart.slack,h.price_level,h.price_level] at z
    have up : h.level x + h.level (h.tip i) ≤ h.day i := (h.range hi mx).2.2
    dsimp only at z l ⊢
    omega
  exact le_rfl

theorem arc_level (run : Change.Lineage G.matrix s t h.code) {i : Node n m}
    (l : (h.code x).2 = some i) (r : (h.code y).1 = some i) :
    h.level x ≤ h.level y := by
  obtain ⟨y',e,le⟩ := Charted.ascends run h.level h.along _ _ l
  exact (h.codeForest run).unique e r ▸ le

end GMP.Panels.FrozenChart
