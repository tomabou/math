import FastLDMI.Arms.Dag.Temp

/-! # Each recursive comparison loses a possible contacting position -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [LinearOrder I] [Field K]
    {s t w r A L J R g h : Finset I} {i j k a b c : I} {φ : I → I}
    {M : I → Symbol I K} {x y z : Symbol I K} {ρ : I → K}
    {P Q : Script I K}

def free (L s t : Finset I) (i : I) := (L \ (s ∪ t)).filter (fun j => j < i)

@[simp] theorem mem_free : k ∈ free L s t i ↔ k ∈ L ∧ k ∉ s ∧ k ∉ t ∧ k < i := by
  simp [free,and_assoc]

theorem arrange (s : Finset I) (i : I) (t : Finset I) (j : I) :
    ∃ g a h b, Arrange s i t j g a h b := by
  rcases le_or_gt j i with n|n
  · exact ⟨_,_,_,_,.keep n⟩
  exact ⟨_,_,_,_,.flip n⟩

theorem Arrange.matchup {M : I → Col I K} (d : Arrange s i t j g a h b)
    (p : Paint M A L φ) (u : Root M A L φ s i) (v : Root M A L φ t j)
    (e : Disjoint s t) : Matchup M A L φ g a (M a) h b := by
  cases d with
  | keep n => exact ⟨p,u.toHold,v,e,n⟩
  | flip n => exact ⟨p,v.toHold,u,e.symm,n.le⟩

theorem Arrange.height (d : Arrange s i t j g a h b) : a = max i j := by
  cases d with
  | keep n => exact (max_eq_left n).symm
  | flip n => exact (max_eq_right n.le).symm

theorem Arrange.regions (d : Arrange s i t j g a h b) : g ∪ h = s ∪ t := by
  cases d with
  | keep => rfl
  | flip => exact union_comm _ _

namespace Matchup
variable {M : I → Col I K} {x : Col I K}
    (m : Matchup M A L φ s i x t j)
    (l : Last L (x.mask t) (M j) k)
include m l

theorem smaller (n : J ⊆ L) (a₁ : a ≤ i)
    (u : t ⊆ g ∪ h ∨ a ≤ j)
    (r : k ∈ g ∪ h ∨ a ≤ k ∨ k ∉ J) :
    (free J g h a).card < (free L s t i).card := by
  have k₁ := mem_free.mpr (And.intro l.1 (m.off l))
  apply card_lt_card
  constructor
  · intro b z
    obtain ⟨b₁,b₂,b₃,b₄⟩ := mem_free.mp z
    refine mem_free.mpr ⟨n b₁,fun v => (b₄.trans_le a₁).not_ge (m.late.ge _ v),?_,
      b₄.trans_le a₁⟩
    intro p
    exact u.elim (fun y => (mem_union.mp (y p)).elim b₂ b₃)
      (fun y => (b₄.trans_le y).not_ge (m.early.ge _ p))
  intro q
  obtain ⟨a,b,c,d⟩ := mem_free.mp (q k₁)
  exact r.elim (fun z => (mem_union.mp z).elim b c)
    (fun z => z.elim d.not_ge (fun y => y a))

theorem shrink (o : k ∉ A) :
    Matchup M A (L.erase k) φ s i x t j ∧
      (free (L.erase k) s t i).card < (free L s t i).card :=
  ⟨m.trim (erase_subset _ _) (fun _ y =>
    mem_erase.mpr ⟨fun z => o (z ▸ y),m.paint.sub y⟩),
    m.smaller l (erase_subset _ _) le_rfl (.inl subset_union_right)
      (.inr (.inr (notMem_erase _ _)))⟩

theorem smaller_pair (n : k ∈ A)
    (d : Arrange (color A φ (φ k)) (φ k) t j g a h b) :
    (free L g h a).card < (free L s t i).card := by
  apply m.smaller l Subset.rfl
  · rw [d.height]
    exact max_le ((m.paint.earlier _ n).trans (m.off l).2.2.le) m.order
  · rw [d.regions];exact Or.inl subset_union_right
  rw [d.regions]
  exact Or.inl (mem_union_left _ (mem_color.mpr ⟨n,rfl⟩))

end Matchup
end FastLDMI.Arms.Dag
