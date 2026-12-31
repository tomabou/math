import Rank2.Forest.Depth

/-!
# Old and new trees requiring fresh numerical contributions

The shift explicitly marks at most twice its scale many trees. Add
all merges and all newly excluded candidates to these marks. Every
other old candidate keeps its projector, and every new candidate
without such a predecessor has bounded multiplicity in this charge.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Charge
open scoped Classical

variable {m p w t : ℕ} {Y Z : Memory m p} {f : Y.nodes → Z.nodes}
    {S : Finset Y.nodes} {i : Y.nodes} {j : Z.nodes}

def marked (f : Y.nodes → Z.nodes) : Finset Y.nodes :=
  Finset.univ.filter fun i => growing f i = true ∨ lost f i = true

def touched (f : Y.nodes → Z.nodes) (S : Finset Y.nodes) : Finset Y.nodes :=
  S ∪ marked f

def novel (f : Y.nodes → Z.nodes) (S : Finset Y.nodes) : Finset Z.nodes :=
  Finset.univ.filter fun j => ¬∃ i, f i = j ∧ i ∉ touched f S

theorem unmarked (hi : i ∉ touched f S) :
    i ∉ S ∧ Y.forest.set i = Z.forest.set (f i) ∧
      (Y.forest.selected i = true → Z.forest.selected (f i) = true) := by
  simpa [touched,marked,growing,lost] using hi

theorem Charge.Carries.novel_bound (hc : Carries Y.forest Z.forest f) (S : Finset Y.nodes) :
    (novel f S).card ≤ (touched f S).card + added Y Z := by
  let H := Added Y.forest.active Z.forest.active
  let g : ↥(touched f S) ⊕ H → Z.nodes :=
    Sum.elim (fun i => f i.val) (fun j => hc.collapse (.inr j))
  have he : novel f S ⊆ Finset.univ.image g := by
    intro j hj
    obtain ⟨k,hk⟩ := hc.onto j
    cases k with
    | inl i =>
      have hi : i ∈ touched f S := by_contra fun hn =>
        (Finset.mem_filter.mp hj).2 ⟨i,hk,hn⟩
      exact Finset.mem_image.mpr ⟨.inl ⟨i,hi⟩,Finset.mem_univ _,hk⟩
    | inr a =>
      exact Finset.mem_image.mpr ⟨.inr a,Finset.mem_univ _,hk⟩
  refine (Finset.card_le_card he).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ,Fintype.card_sum,Fintype.card_coe]
  exact le_rfl

theorem Account.marked_bound (h : Account Y Z f w t) :
    (marked f).card ≤ 3*drop Y Z := by
  have he : marked f = (Finset.univ.filter (fun i => growing f i)) ∪
      (Finset.univ.filter (fun i => lost f i)) := by ext; simp [marked]
  rw [he]
  apply (Finset.card_union_le ..).trans
  change number (growing f) + number (lost f) ≤ _
  have := h.growth
  have := h.cost
  omega

theorem Account.touched_bound (h : Account Y Z f w t) (S : Finset Y.nodes) :
    (touched f S).card ≤ S.card + 3*drop Y Z :=
  (Finset.card_union_le ..).trans (Nat.add_le_add_left h.marked_bound _)

theorem Account.novel_bound (h : Account Y Z f w t) (S : Finset Y.nodes) :
    (novel f S).card ≤ S.card + 4*drop Y Z := by
  apply (h.carry.novel_bound _).trans
  have := h.touched_bound S
  have := h.cost
  omega

theorem old_or_novel (h : j ∉ novel f S) : ∃ i, f i = j ∧ i ∉ touched f S := by
  simpa [novel] using h

end Rank2.Forest
