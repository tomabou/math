import NR53.GateBlock

/-! Rectangular exchanges as principal tests of a bipartite form. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset Module
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] (M : Matrix I J F)

def biForm := fromBlocks (0 : Matrix I I F) M (-Mᵀ) 0

theorem bi_mul (x : I ⊕ J → F) :
    biForm M *ᵥ x = Sum.elim (M *ᵥ x ∘ Sum.inr) (-(Mᵀ *ᵥ x ∘ Sum.inl)) := by
  rw [biForm,fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_add,add_zero,neg_mulVec]

theorem bi_alt : Alt (biForm M) := by
  intro x
  rw [bi_mul,dotProduct,Fintype.sum_sum_type]
  change x ∘ Sum.inl ⬝ᵥ (M *ᵥ x ∘ Sum.inr) + x ∘ Sum.inr ⬝ᵥ -(Mᵀ *ᵥ x ∘ Sum.inl) = 0
  rw [dotProduct_neg,dotProduct_transpose_mulVec,add_neg_cancel]

theorem bi_inj : Regular (biForm M) ↔
    Function.Injective M.mulVec ∧ Function.Injective Mᵀ.mulVec := by
  constructor
  · intro h
    constructor
    · intro x y e
      have u := h.inject (a₁ := Sum.elim 0 x) (a₂ := Sum.elim 0 y) (by
        rw [bi_mul,bi_mul]
        change Sum.elim (M *ᵥ x) (-(Mᵀ *ᵥ 0)) = Sum.elim (M *ᵥ y) (-(Mᵀ *ᵥ 0))
        rw [e])
      exact funext fun i => congrFun u (.inr i)
    · intro x y e
      have u := h.inject (a₁ := Sum.elim x 0) (a₂ := Sum.elim y 0) (by
        rw [bi_mul,bi_mul]
        change Sum.elim (M *ᵥ 0) (-(Mᵀ *ᵥ x)) = Sum.elim (M *ᵥ 0) (-(Mᵀ *ᵥ y))
        rw [e])
      exact funext fun i => congrFun u (.inl i)
  · rintro ⟨h,g⟩ x q
    rw [bi_mul] at q
    have a : x ∘ Sum.inr = 0 := h (by rw [mulVec_zero]; exact funext fun i => congrFun q (.inl i))
    have b : x ∘ Sum.inl = 0 := g (by
      rw [mulVec_zero,← neg_eq_zero]
      exact funext fun i => congrFun q (.inr i))
    exact funext fun i => Sum.rec (motive := fun i => x i = 0) (congrFun b) (congrFun a) i

theorem bi_regular : Regular (biForm M) ↔
    LinearIndependent F M.col ∧ Fintype.card I = Fintype.card J := by
  rw [bi_inj,mulVec_injective_iff]
  refine and_congr_right fun h => ?_
  constructor
  · intro u
    have v := (mulVec_injective_iff.mp u).fintype_card_le_finrank
    have y := h.fintype_card_le_finrank
    rw [finrank_pi] at v y
    exact le_antisymm v y
  · intro e
    have u : Function.Surjective M.mulVecLin :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_pi,finrank_pi,e])).mp (mulVec_injective_iff.mpr h)
    intro x y q
    apply dual_eq
    intro z
    obtain ⟨r,g⟩ := u z
    change M *ᵥ r = z at g
    rw [← g,dotProduct_comm,dotProduct_comm _ y,← dotProduct_transpose_mulVec M r x,
      ← dotProduct_transpose_mulVec M r y,q]

end NR53.Skew
