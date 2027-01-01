import FastLDMI.Arms.Dag.Recurse

/-! # Accounting for ordinary classes absorbed by recursive calls -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [LinearOrder I] [Field K]
    {s t w r A L J R g h : Finset I} {i j k a b c : I} {φ : I → I}
    {M : I → Col I K} {x d : Col I K}

def fresh (A : Finset I) (φ : I → I) (s t w : Finset I) :=
  (roots A φ ∩ w) \ (s ∪ t)

@[simp] theorem mem_fresh :
    k ∈ fresh A φ s t w ↔ k ∈ roots A φ ∧ k ∈ w ∧ k ∉ s ∧ k ∉ t := by
  simp only [fresh,mem_sdiff,mem_inter,mem_union,not_or,and_assoc]

theorem Arrange.fresh_eq (d : Arrange s i t j g a h b) (A : Finset I) (φ : I → I)
    (w : Finset I) : fresh A φ g h w = fresh A φ s t w := by
  rw [fresh,d.regions];rfl

theorem fresh_count (d : Disjoint g h) (u : k ∉ g) (v : k ∉ h)
    (s₁ : g ⊆ w) (s₂ : h ⊆ w) (k₁ : k ∈ w) : g.card + h.card + 1 ≤ w.card := by
  rw [← card_union_of_disjoint d,← card_insert_of_notMem
    (show k ∉ g ∪ h from fun z => (mem_union.mp z).elim u v)]
  exact card_le_card (insert_subset k₁ (union_subset s₁ s₂))

namespace Matchup
variable (m : Matchup M A L φ s i x t j) (l : Last L (x.mask t) (M j) k)
    (n : k ∈ A)
include m l n

theorem fresh_pair
    (q : Joined M A L φ (color A φ (φ k)) (φ k) (M (φ k)) t j (M j) w a)
    (z : Joined M A L φ s i x w a (M a) r b) :
    (fresh A φ (color A φ (φ k)) t w).card + (fresh A φ s w r).card + 1 ≤
      (fresh A φ s t r).card := by
  have f := m.paint.fixed _ n
  have p : φ k ∈ color A φ (φ k) := mem_color.mpr (mem_roots.mp f)
  have y := (m.after_zero l n q).sep
  refine fresh_count (k := φ k) ?_ ?_ ?_ ?_ ?_ ?_
  · exact disjoint_left.mpr fun _ a b => (mem_fresh.mp b).2.2.2 (mem_fresh.mp a).2.1
  · exact fun v => (mem_fresh.mp v).2.2.1 p
  · exact fun v => (mem_fresh.mp v).2.2.2 (q.left p)
  · intro u v
    obtain ⟨e,h,_,g⟩ := mem_fresh.mp v
    exact mem_fresh.mpr ⟨e,z.right h,disjoint_left.mp y.symm h,g⟩
  · intro u v
    obtain ⟨e,h,o,g⟩ := mem_fresh.mp v
    exact mem_fresh.mpr ⟨e,h,o,fun f => g (q.right f)⟩
  exact mem_fresh.mpr ⟨f,z.right (q.left p),disjoint_left.mp y.symm (q.left p),
    disjoint_left.mp (m.first_away l n) p⟩

theorem fresh_temp (v : (M j).r k ≠ 0)
    (q : Joined M A L φ ∅ k d (color A φ (φ k)) (φ k) (M (φ k)) w a)
    (z : Joined M A L φ t j (M j) w a (M a) r b) :
    (fresh A φ ∅ (color A φ (φ k)) w).card + (fresh A φ t w r).card + 1 ≤
      (fresh A φ s t (s ∪ r)).card := by
  have f := m.paint.fixed _ n
  have p : φ k ∈ color A φ (φ k) := mem_color.mpr (mem_roots.mp f)
  have h := (m.off l).2.2
  have g := m.paint.earlier _ n
  have y := m.after_temp l n v q
  have o : Disjoint s w := by
    refine disjoint_left.mpr fun t c e => ?_
    have a := q.extra t e (notMem_empty _) (disjoint_left.mp (m.late.away n (m.off l).1) c)
    exact a.not_ge ((max_le h.le (g.trans h.le)).trans (m.late.owner c))
  refine fresh_count (k := φ k) ?_ ?_ ?_ ?_ ?_ ?_
  · exact disjoint_left.mpr fun _ a b => (mem_fresh.mp b).2.2.2 (mem_fresh.mp a).2.1
  · exact fun r => (mem_fresh.mp r).2.2.2 p
  · exact fun r => (mem_fresh.mp r).2.2.2 (q.right p)
  · intro u r
    obtain ⟨e,j,_,_⟩ := mem_fresh.mp r
    exact mem_fresh.mpr ⟨e,mem_union_right _ (z.right j),
      disjoint_left.mp o.symm j,disjoint_left.mp y.sep.symm j⟩
  · intro u r
    obtain ⟨e,j,o,g⟩ := mem_fresh.mp r
    have a := z.extra u j o g
    exact mem_fresh.mpr ⟨e,mem_union_right _ j,
      fun p => a.not_ge ((max_le m.order (y.order.trans m.order)).trans (m.late.owner p)),o⟩
  exact mem_fresh.mpr ⟨f,mem_union_right _ (z.right (q.right p)),
    disjoint_left.mp o.symm (q.right p),disjoint_left.mp y.sep.symm (q.right p)⟩

end Matchup
end FastLDMI.Arms.Dag
