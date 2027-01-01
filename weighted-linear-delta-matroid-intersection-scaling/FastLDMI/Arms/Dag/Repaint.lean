import FastLDMI.Arms.Dag.Space

/-! # Commit a failed comparison to the permanent partition -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [LinearOrder I] [Field K]
    {s t w r A L J R : Finset I} {i j k a b c : I} {φ : I → I}
    {M : I → Col I K}

def repaint (φ : I → I) (w : Finset I) (k i : I) := if i ∈ w then k else φ i

theorem Paint.recolor (p : Paint M A L φ) (g : Root M A L φ w k) :
    Paint M A L (repaint φ w k) := by
  refine ⟨p.toBase,?_,?_,?_⟩
  · intro i n
    by_cases z : i ∈ w
    · simp [repaint,z,g.mem,g.subset g.mem]
    obtain ⟨l,d⟩ := mem_roots.mp (p.fixed i n)
    simp [repaint,z,(g.closed i n).not.mpr z,l,d]
  · intro i n
    by_cases z : i ∈ w
    · rw [repaint,if_pos z];exact g.ge _ z
    rw [repaint,if_neg z];exact p.earlier _ n
  intro i n
  by_cases z : i ∈ w
  · rw [repaint,if_pos z]
    apply (g.ratio _ z).sub
    intro j e
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,fun a =>
      (mem_sdiff.mp e).2 (mem_color.mpr ⟨g.subset a,if_pos a⟩)⟩
  rw [repaint,if_neg z]
  apply (p.entry _ n).sub
  intro j e
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,fun a => (mem_sdiff.mp e).2 ?_⟩
  obtain ⟨m,d⟩ := mem_color.mp a
  have u : j ∉ w := fun l => z ((g.closed _ n).mp (d ▸ (g.closed _ m).mpr l))
  exact mem_color.mpr ⟨m,(if_neg u).trans d⟩

theorem repaint_roots (_p : Paint M A L φ) (g : Root M A L φ w k) :
    roots A (repaint φ w k) = insert k (roots A φ \ w) := by
  ext j
  by_cases e : j ∈ w
  · rw [mem_roots,repaint,if_pos e,mem_insert,mem_sdiff]
    simp [g.subset e,e,eq_comm]
  simp [repaint,e,show j ≠ k from fun v => e (v.symm ▸ g.mem)]

theorem root_cost (p : Paint M A L φ) (g : Root M A L φ w k)
    (s₁ : i ∈ roots A φ) (s₂ : j ∈ roots A φ)
    (n : i ∈ w) (m : j ∈ w) (d : i ≠ j) :
    (roots A (repaint φ w k)).card +
      (fresh A φ (color A φ i) (color A φ j) w).card + 1 ≤
    (roots A φ).card := by
  let h := fresh A φ (color A φ i) (color A φ j) w
  have u : h ⊆ roots A φ ∩ w := sdiff_subset
  have e : i ∉ h := fun v => (mem_fresh.mp v).2.2.1 (mem_color.mpr (mem_roots.mp s₁))
  have f : j ∉ h := fun v => (mem_fresh.mp v).2.2.2 (mem_color.mpr (mem_roots.mp s₂))
  have r := card_le_card (insert_subset (mem_inter.mpr ⟨s₁,n⟩)
    (insert_subset (mem_inter.mpr ⟨s₂,m⟩) u))
  rw [card_insert_of_notMem (by simp [d,e]),card_insert_of_notMem f] at r
  have a := card_sdiff_add_card_inter (roots A φ) w
  rw [repaint_roots p g,card_insert_of_notMem (by simp [g.mem])]
  change _ + h.card + 1 ≤ _
  omega

end FastLDMI.Arms.Dag
