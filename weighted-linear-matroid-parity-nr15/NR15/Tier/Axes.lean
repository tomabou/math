import NR15.Tier.Augment

/-! The extra axes uniquely determine the two anchor coordinates. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior.Augment
open NR53.Wedge NR53.Skew Module Finset Active Sum
variable {F R I : Type} [Field F] [DecidableEq I] [DecidableEq R] [Fintype I] [Fintype R]
  {A : I × Bool → R → F} {s : Label I} {v : PairId I R × Bool → F}

omit [Fintype I] [Fintype R] in
theorem support (h : Sparse (pad I R |>.lift s) v) : Sparse s (restrict v) := by
  intro i n b
  exact h _ (mt ((pad I R).mem_lift s i).mp n) b

omit [Fintype R] in
theorem sparse_lift {v : I × Bool → F} (h : Sparse s v) :
    Sparse ((pad I R).lift s) (extendCol v) := by
  rintro (i|j) n b
  · exact h _ (mt ((pad I R).mem_lift s i).mpr n) b
  · simp [extendCol,mt (in_pad _ _).mpr n]

theorem formula (A : I × Bool → R → F) (h : Sparse ((pad I R).lift s) v) :
    extend (matrix A) v = embedRow F R (extend A (restrict v)) +
      ∑ b, ((∑ i : I, v (inl i,b)) + v (anchor I R,b)) • axis F (inr b) := by
  change ∑ k, v k • matrix A k =
    embedRow F R (∑ k : I × Bool, v (inl k.1,k.2) • A k) + _
  have isolate (b : Bool) : ∑ j : Extra R, v (inr j,b) • matrix A (inr j,b) =
      v (anchor I R,b) • axis F (inr b) := by
    let a : Extra R := ⟨(inr false,inr true),by simp⟩
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · change v (anchor I R,b) • matrix A (anchor I R,b) = _
      rw [at_anchor]
    intro j _ ne
    have n : inr j ∉ (pad I R).lift s := mt (in_pad _ _).mp
      (fun g => ne (Sum.inr.inj g))
    rw [h _ n _,zero_smul]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (γ := I)]
  rw [map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_sum_type,isolate,map_sum,add_smul,sum_smul]
  simp only [matrix,smul_add,map_smul,sum_add_distrib,add_assoc]

theorem primal (A : I × Bool → R → F) (h : Sparse ((pad I R).lift s) v) :
    extend (matrix A) v = 0 ↔ extend A (restrict v) = 0 ∧
      ∀ b, v (anchor I R,b) = -(∑ i : I, v (inl i,b)) := by
  rw [formula A h]
  constructor
  · intro k
    constructor
    · ext i
      simpa [embedRow,axis] using congrFun k (inl i)
    · intro b
      apply eq_neg_of_add_eq_zero_left
      have t := congrFun k (inr b)
      cases b <;> simpa [embedRow,axis,Pi.single_apply,add_comm] using t
  · rintro ⟨e,u⟩
    simp [e,u]

end NR15.Tier.Exterior.Augment
