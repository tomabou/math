import Rank2.Internal.Hub

/-! An order-free formula for the sum of the responses of a scalar
ordered table. Monochromatic triangles will be ruled out separately. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut

variable {I K : Type} [Field K] {R : I → I → Prop} {V : Set I}

structure Chain (V : Set I) (R : I → I → Prop) : Prop where
  strict : ∀ i ∈ V, ¬ R i i
  total : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → (R i j ↔ ¬ R j i)
  trans : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, R i j → R j k → R i k

theorem Chain.last (h : Chain V R) (S : Finset I) (hs : ∀ i ∈ S, i ∈ V)
    (hn : S.Nonempty) : ∃ t ∈ S, ∀ i ∈ S, i ≠ t → R i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert x S hx ih =>
    have h₀ : x ∈ V := hs _ (Finset.mem_insert_self ..)
    have h₁ (i) (hi : i ∈ S) := hs i (Finset.mem_insert_of_mem hi)
    by_cases he : S.Nonempty
    · obtain ⟨t,ht,hm⟩ := ih h₁ he
      have h₂ := h₁ t ht
      by_cases e : R x t
      · refine ⟨t,Finset.mem_insert_of_mem ht,?_⟩
        intro i hi hit
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact e
        · exact hm _ hi hit
      · have f : R t x := (h.total t h₂ x h₀ (by rintro rfl; contradiction)).mpr e
        refine ⟨x,Finset.mem_insert_self ..,?_⟩
        intro i hi hix
        have hi' := (Finset.mem_insert.mp hi).resolve_left hix
        by_cases hit : i = t
        · subst i; exact f
        exact h.trans i (h₁ i hi') t h₂ x h₀ (hm _ hi' hit) f
    · have hem := Finset.not_nonempty_iff_eq_empty.mp he
      subst S; exact ⟨x,by simp,by simp⟩

open scoped Classical in
def before (S : Finset I) (R : I → I → Prop) (v : I → Col K) (t : I) :=
  ∑ i ∈ S, if R i t then v i else 0

theorem Chain.telescope (h : Chain V R) (S : Finset I) (hs : ∀ i ∈ S, i ∈ V)
    (a b : I → K) (z : Col K) (v : I → Col K)
    (he : ∀ i ∈ S, a i • (z + before S R v i + v i) = b i • (z + before S R v i)) :
    (∏ i ∈ S, a i) • (z + ∑ i ∈ S, v i) = (∏ i ∈ S, b i) • z := by
  classical
  induction S using Finset.strongInductionOn
  · rename_i S ih
    by_cases hn : S.Nonempty
    · obtain ⟨t,ht,hmax⟩ := h.last S hs hn
      have hp : before S R v t = ∑ i ∈ S.erase t, v i := by
        rw [before,← Finset.add_sum_erase _ _ ht,ite_eq_right (h.strict _ (hs _ ht)),zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨hit,hi⟩ := Finset.mem_erase.mp hi
        exact ite_eq_left (hmax i hi hit)
      have hr (i : I) (hi : i ∈ S.erase t) : before S R v i = before (S.erase t) R v i := by
        obtain ⟨hit,hi⟩ := Finset.mem_erase.mp hi
        have hd := (h.total _ (hs _ hi) _ (hs _ ht) hit).mp (hmax _ hi hit)
        rw [before,before,← Finset.add_sum_erase _ _ ht,ite_eq_right hd,zero_add]
      have hl := ih (S.erase t) (Finset.erase_ssubset ht)
        (fun i hi => hs _ (Finset.mem_of_mem_erase hi))
        (fun i hi => by rw [← hr i hi]; exact he i (Finset.mem_of_mem_erase hi))
      have hv := he t ht
      rw [hp] at hv
      rw [← Finset.prod_erase_mul _ _ ht,← Finset.mul_prod_erase _ _ ht,
        ← Finset.sum_erase_add _ _ ht,← add_assoc,mul_smul,hv,smul_comm,hl,mul_smul]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end Rank2.Internal.Star
