import Rank2.Large.Stage
import Rank2.MovePivot

/-! Selected coordinate panels of a tall matrix can be computed by successively thinning their union. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {m n p d s N w H G v t r b h k : ℕ}
  {I J A B E F K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] [DecidableEq F] {g : Gauge K}

open Elim
variable {U : Matrix E I K} {S T : Finset I} {Q : Matrix S E K}

omit [DecidableEq K] [Fintype E] [Fintype I] [DecidableEq E] in
theorem space_image (U : Matrix E I K) (S : Finset I) (T : Finset S) :
    space U (T.image ((↑) : S → I)) = space (pick U S) T := by
  simp only [space,coe_image,Set.image_image]
  rfl

omit [DecidableEq K] [Fintype I] [DecidableEq E] in
theorem chosen (h : Pivot (pick U S) r Q) :
    let T := (pinSet Q).image ((↑) : S → I)
    T.card ≤ Fintype.card E ∧ space U T = space U S := by
  refine ⟨card_image_le.trans ?_,?_⟩
  · rw [pinSet_card h,← h.rank]
    exact rank_le_card_height _
  · rw [space_image,pinSet_span h,space_range]
    rfl

omit [DecidableEq K] [DecidableEq E] in
theorem seen_of_span (h : space U S = U.mulVecLin.range) :
    Seen S Uᵀ.mulVecLin.range := by
  have he : U.mulVecLin.range ≤ (pick U S).mulVecLin.range := by
    rw [space_range] at h
    exact h.ge
  obtain ⟨A,ha⟩ := range_factor he
  have ht : Aᵀ * (axes K S * Uᵀ) = Uᵀ := by
    rw [← Matrix.transpose_transpose (axes K S),← Matrix.transpose_mul,
      ← Matrix.transpose_mul,pick_eq,← ha]
  rintro _ ⟨x,rfl⟩ h0
  have hx := (zero_on S (Uᵀ *ᵥ x)).mpr h0
  rw [mulVecLin_apply,← ht,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]

def cell (f : I ↪ Fin s × Fin s) (j : Fin s) := univ.filter fun i => (f i).1 = j

omit [DecidableEq I] in
theorem cell_card (f : I ↪ Fin s × Fin s) (j : Fin s) : (cell f j).card ≤ s := by
  have hi : Set.InjOn (fun i => (f i).2) (cell f j) := by
    intro x hx y hy he
    exact f.injective (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he)
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans (Fintype.card_fin _).le

def cells (f : I ↪ Fin s × Fin s) : List (Fin s) → Finset I
  | [] => ∅
  | i::l => cells f l ∪ cell f i

theorem cells_cover (f : I ↪ Fin s × Fin s) :
    cells f (List.finRange s) = univ := by
  have hh (i : I) (l : List (Fin s)) (h : (f i).1 ∈ l) : i ∈ cells f l := by
    induction l with
    | nil => simp at h
    | cons j l ih =>
      rw [cells,mem_union]
      rcases List.mem_cons.mp h with he|he
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,he⟩)
      · exact Or.inl (ih he)
  exact eq_univ_of_forall fun i => hh i _ (by simp)

end Rank2.PivotLocal
