import FastLDMI.Blocking.Pipe.Tickets

/-! Local potential of current representative labels. A merge
that introduces any earlier representative costs no new suffix slot. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

def anchors (H : Finset I) (φ : I → I) (U : Finset I) := U.image φ ∩ H

def slot (H U : Finset I) := if U ⊆ H then (1 : ℕ) else 0

omit [Fintype I]

theorem anchors_sub (v : U ⊆ T) : anchors H φ U ⊆ anchors H φ T :=
  inter_subset_inter (image_mono _ v) Subset.rfl

theorem anchors_mem :
    i ∈ anchors H φ U ↔ (∃ j ∈ U, φ j = i) ∧ i ∈ H := by
  rw [anchors,mem_inter,mem_image]

theorem anchors_union (a : Full T φ U) (d : Disjoint V U)
    (m : V ⊆ T) :
    (anchors H φ U).card + (anchors H φ V).card ≤
      (anchors H φ (U ∪ cluster T φ V)).card := by
  have r : Disjoint (anchors H φ U) (anchors H φ V) :=
    ((a.color_zero d m).symm).mono inter_subset_left inter_subset_left
  rw [←card_union_of_disjoint r]
  exact card_le_card (union_subset (anchors_sub subset_union_left)
    (anchors_sub ((clustered m).trans subset_union_right)))

theorem credit (g : Scheme T H φ B) (m : Full T φ U)
    (v : i ∈ U) :
    slot H U ≤ (anchors H φ U).card := by
  unfold slot
  split
  · next e => exact card_pos.mpr ⟨_,mem_inter.mpr
      ⟨mem_image_of_mem _ v,e (m.fixed g v)⟩⟩
  exact Nat.zero_le _

theorem changed (g : Scheme T H φ B) (u : Full T φ U)
    (n : U.Nonempty) :
    (anchors H (repaint U φ) T).card + (anchors H φ U).card ≤
      (anchors H φ T).card + slot H U := by
  obtain ⟨i,v⟩ := n
  let D := if U ⊆ H then ({pin U i} : Finset I) else ∅
  have c : D.card = slot H U := by
    unfold D slot
    split <;> simp
  have b : anchors H (repaint U φ) T ⊆ (anchors H φ T \ anchors H φ U) ∪ D := by
    intro j w
    obtain ⟨⟨k,m,rfl⟩,q⟩ := anchors_mem.mp w
    by_cases f : k ∈ U
    · have y : repaint U φ k = pin U i := (repaint_eq f v).trans (if_pos v)
      rw [y] at q ⊢
      have s := (pin_minimal v).whole g u q
      exact mem_union_right _ (by simp [D,s])
    rw [repaint,if_neg f] at q ⊢
    refine mem_union_left _ (mem_sdiff.mpr ⟨anchors_mem.mpr ⟨⟨k,m,rfl⟩,q⟩,?_⟩)
    intro n
    obtain ⟨⟨l,t,e⟩,_⟩ := anchors_mem.mp n
    exact f (u.2 _ t (in_fiber.mpr ⟨m,e.symm⟩))
  have j := (card_le_card b).trans (card_union_le _ _)
  have x := card_sdiff_add_card_eq_card (anchors_sub (H:=H) (φ:=φ) u.1)
  omega

end
end FastLDMI.Blocking.Route.Pipe
