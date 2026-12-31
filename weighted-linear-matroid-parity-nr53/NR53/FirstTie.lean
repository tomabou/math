import NR53.Axial
import NR53.PriceTest

/-! Passing from normalized pairs to the input preserves every
completed basis, including completions with prescribed unit IDs. -/
set_option autoImplicit false
noncomputable section
namespace NR53
open Finset Matrix Module Skew Wedge
variable {F : Type} [Field F] {r p e : ℕ}
  {A B : Mat F r p} {w : Fin p → ℤ} {D : Prices r e}
  {a : Fin r → ℤ} {b : Fin p × Bool → ℤ} {J K : Selection p} {S T : Selection r}

theorem same_space (h : ∀ i, plane A i = plane B i) (J : Selection p) :
    space A J = space B J := by
  apply le_antisymm
  · rw [space_le]; intro i u; rw [h]; exact plane_le u
  · rw [space_le]; intro i u; rw [← h]; exact plane_le u

theorem join_span_eq (A : Mat F r p) (J : Selection p) (S : Selection r) :
    Submodule.span F (Set.range (augmented A J S)) =
      space A J ⊔ Submodule.span F (Set.range (singleColumn F S)) := by
  rw [space,← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨(i|i),rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr i,rfl⟩

theorem same_completed (h : ∀ i, plane A i = plane B i) (J : Selection p) (S : Selection r) :
    Completed A J S ↔ Completed B J S := by
  have q : Submodule.span F (Set.range (augmented A J S)) =
      Submodule.span F (Set.range (augmented B J S)) := by
    rw [join_span_eq,join_span_eq,same_space h]
  have r := congrArg (fun V : Submodule F (Fin r → F) => finrank F V) q
  simp only [Completed,linearIndependent_iff_card_eq_finrank_span,Set.finrank]
  exact and_congr (by rw [r]) Iff.rfl

def exposed (A : Mat F r p) (J : Selection p) (S : Selection r) :
    Matrix ↥(Sᶜ) (↥J × Bool) F :=
  (selected A J).submatrix Subtype.val id

theorem exposed_iff (A : Mat F r p) (J : Selection p) (S : Selection r) :
    Regular (biForm (exposed A J S)) ↔ Completed A J S := by
  have c (x : Fin r) : x ∉ S ↔ ∃ i : ↥(Sᶜ), i.val = x := by simp
  rw [bi_regular,projected_iff c,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin]
  refine and_congr Iff.rfl ?_
  have h : S.card ≤ r := (card_le_univ _).trans_eq (Fintype.card_fin _)
  omega

/-! W.5 at the entrance of the digit. The entire family of tight
solutions, with all unit IDs retained, is represented by a single
ordinary matrix. No rank assumptions on the input or an individual
pair are used. -/
namespace Axial
variable (h : Axial A w B a b) (t : ∀ i, a i = -(2*D.price i))

include h t

theorem total (J : Selection p) (S : Selection r) :
    (∑ i : ↥(Sᶜ), a i.val) + (∑ j : ↥J × Bool, b (j.1.val,j.2)) =
      2*slack w D ∅ univ J S := by
  have v : (∑ j : ↥J × Bool, b (j.1.val,j.2)) = ∑ i ∈ J, 2*w i := by
    rw [Fintype.sum_prod_type,← sum_coe_sort J (fun i => 2*w i)]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool,add_comm,h.sum]
  rw [v,sum_coe_sort (Sᶜ) a,slack_formula (subset_univ _)]
  have y : (univ \ S) = Sᶜ := by ext; simp
  simp only [cost,y,t,sum_neg_distrib,← mul_sum,sum_empty]
  ring

theorem exact (J : Selection p) (S : Selection r) :
    Completed (restrictPrice B a b) J S ↔ Tight A w D ∅ univ J S := by
  have f := bi_price (exposed B J S) (fun i => a i.val) (fun j => b (j.1.val,j.2))
    (fun i j => h.contact i.val (j.1.val,j.2))
  have q : exposed (restrictPrice B a b) J S =
      restrictPrice (exposed B J S) (fun i => a i.val) (fun j => b (j.1.val,j.2)) := rfl
  rw [← exposed_iff,q,f.2,exposed_iff,same_completed h.plane,h.total t]
  exact ⟨fun ⟨x,e⟩ => ⟨x,subset_univ _,by omega⟩,
    fun x => ⟨x.basis,by rw [x.exactCost,mul_zero]⟩⟩

end Axial

end NR53
