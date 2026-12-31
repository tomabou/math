import NR53.Footprint

/-! Cancellation of pivot prices and evenness on each live cut after
removing matched axes. Neither conclusion uses division in the field. -/
set_option autoImplicit false
noncomputable section
namespace NR53
open Matrix Finset CrossInverse
variable {F : Type} [Field F] {r e : ℕ} {D : Prices r e}
  {K B : Matrix (Fin r) (Fin r) F} {P : Selection r}

def Bipartite (K : Matrix (Fin r) (Fin r) F) (P : Selection r) :=
  ∀ x z, K x z ≠ 0 → x ∉ P ∧ z ∈ P

namespace CrossInverse

def omitted (B : Matrix (Fin r) (Fin r) F) := used B ∪ used Bᵀ
def retained (B : Matrix (Fin r) (Fin r) F) := univ \ omitted B

theorem sides (b : CrossInverse (D.face K) B) (a : D.located K) (p : Bipartite K P) :
    used B ⊆ P ∧ Disjoint (used Bᵀ) P := by
  obtain ⟨f,nz⟩ := b.matching
  have t (x) := p _ _ (a.equal (nz x)).2.2
  refine ⟨fun i hi => (t ⟨i,hi⟩).2,disjoint_left.mpr ?_⟩
  intro j hj m
  obtain ⟨i,h⟩ := f.surjective ⟨j,hj⟩
  have u := (t i).1
  rw [h] at u
  exact u m

theorem disjoint (b : CrossInverse (D.face K) B) (a : D.located K) (p : Bipartite K P) :
    Disjoint (used B) (used Bᵀ) :=
  (b.sides a p).2.symm.mono_left (b.sides a p).1

theorem lost (b : CrossInverse (D.face K) B) (a : D.located K) (p : Bipartite K P) :
    (retained B).card + 2*(used B).card = r := by
  have t := card_sdiff_add_card_eq_card (subset_univ (omitted B))
  rw [show (omitted B).card = 2*(used B).card by
    rw [omitted,card_union_of_disjoint (b.disjoint a p),← b.size,two_mul],
    card_univ,Fintype.card_fin] at t
  exact t

theorem price (b : CrossInverse (D.face K) B) (a : D.located K) (p : Bipartite K P) :
    cost D.price (retained B) = cost D.price univ := by
  obtain ⟨f,nz⟩ := b.matching
  have c : ∑ i ∈ omitted B, D.price i = 0 := by
    rw [omitted,sum_union (b.disjoint a p),sum_subtype (used B) (fun _ => Iff.rfl),
      sum_subtype (used Bᵀ) (fun _ => Iff.rfl),← Equiv.sum_comp f,← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    rw [(a.equal (nz i)).1,add_neg_cancel]
  unfold cost retained
  exact (add_zero _).symm.trans (c ▸ sum_sdiff (subset_univ (omitted B)) (f := D.price))

theorem odd (b : CrossInverse (D.face K) B) (a : D.located K)
    (p : Bipartite K P) (h : D.oddSides univ) : D.oddSides (retained B) := by
  obtain ⟨f,nz⟩ := b.matching
  intro j hj
  let S := D.side j
  have count : (used Bᵀ ∩ S).card = (used B ∩ S).card := by
    rw [← filter_mem_eq_inter,← filter_mem_eq_inter,card_filter,card_filter,
      sum_subtype (used Bᵀ) (fun _ => Iff.rfl),sum_subtype (used B) (fun _ => Iff.rfl),
      ← Equiv.sum_comp f]
    apply sum_congr rfl
    intro i _
    have d := (a.equal (nz i)).2.1
    have eq : D.dist (f i).val i.val = 0 := by rw [d,D.dist_self]
    exact if_congr (Prices.zero_dist_same eq j hj) rfl rfl
  have eq : (omitted B ∩ S).card = 2*(used B ∩ S).card := by
    rw [omitted,union_inter_distrib_right,card_union_of_disjoint
      ((b.disjoint a p).mono inter_subset_left inter_subset_left),count,two_mul]
  have all : retained B ∩ S = S \ (omitted B ∩ S) := by
    ext; simp [retained]; tauto
  have len := card_sdiff_add_card_eq_card (show omitted B ∩ S ⊆ S from inter_subset_right)
  have t := h j hj
  unfold Prices.parity at t ⊢
  rw [univ_inter] at t
  change S.card % 2 = 1 at t
  rw [all]
  omega

end CrossInverse
end NR53
