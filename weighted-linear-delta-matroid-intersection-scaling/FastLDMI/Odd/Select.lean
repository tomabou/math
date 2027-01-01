import FastLDMI.Odd.Border

/-!
# Selecting a maximal regular principal submatrix

Zero rows and columns outside the common prefix are allowed.
The same row mask is used on both sides because the clipped
matrix is alternating.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}

def clip (A : Sq K d) (J : Finset (Fin d)) : Sq K d :=
  of fun i j => if i ∈ J ∧ j ∈ J then A i j else 0

theorem clip_alt (a : Alt A) (J : Finset (Fin d)) : Alt (clip A J) := by
  constructor
  · intro i; simp [clip,a.diag]
  · intro i j
    by_cases u : i ∈ J <;> by_cases v : j ∈ J <;> simp [clip,u,v,a.skew i j]

theorem row_zero (b : RowBasis B D) (v : Fin d → K) (h : ∀ i ∈ mask D, (B *ᵥ v) i = 0) :
    B *ᵥ v = 0 := by
  ext i
  obtain ⟨w,s,_,e⟩ := b.prefixSpan i
  have y : w ⬝ᵥ (B *ᵥ v) = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases g : D j
    · rw [h _ (mem_mask.mpr g),mul_zero]
    · rw [s _ (by simpa using g),zero_mul]
  rw [dotProduct_mulVec] at y
  have q : w ᵥ* B = B i := funext e
  rw [q] at y
  exact y

theorem regular (a : Alt B) (b : RowBasis B D) : Reg B (mask D) := by
  intro v h
  have y := row_zero b v h.2
  refine b.independent v (fun i q => h.1 i (by simp [q])) (fun j => ?_)
  have t : (B *ᵥ v) j = 0 := congrFun y j
  calc
    _ = - (B *ᵥ v) j := by
      simp only [mulVec,dotProduct,← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [a.skew i j,mul_neg,mul_comm]
    _ = 0 := by rw [t,neg_zero]

theorem selected (b : RowBasis (clip A J) D) : mask D ⊆ J := by
  intro i e
  by_contra o
  have s : supported D (Star.unitVec K i) := by
    intro j h
    have n : i ≠ j := by rintro rfl; simp [h] at e
    simp [n]
  have y := b.independent _ s (by
    intro j
    rw [sum_eq_single i]
    · simp [clip,o]
    · intro l _ h; simp [Ne.symm h]
    · simp) i
  simp at y

theorem regular_prefix (a : Alt A) (b : RowBasis (clip A J) D) : Reg A (mask D) :=
  (regular (clip_alt a J) b).congr (fun i h j e => by simp [clip,selected b h,selected b e])

theorem residual_axis (a : Alt A) (b : RowBasis (clip A J) D) (u : i ∈ J \ mask D) :
    ∃ v, Null A J v ∧ ∀ j ∈ J \ mask D, v j = if i = j then 1 else 0 := by
  obtain ⟨w,s,_,y⟩ := b.prefixSpan i
  let v := Star.unitVec K i - w
  have t (j) (h : j ∉ mask D) : v j = if i = j then 1 else 0 := by
    have x : D j = false := by simpa using h
    simp [v,s _ x,Star.delta]
  have vi := (mem_sdiff.mp u).1
  have h : Supp J v := by
    intro j hj
    have d : i ≠ j := by rintro rfl; exact hj vi
    rw [t j (fun q => hj (selected b q)),if_neg d]
  refine ⟨v,⟨h,?_⟩,fun j g => t _ (mem_sdiff.mp g).2⟩
  intro j hj
  have z : v ᵥ* clip A J = 0 := by
    have r : w ᵥ* clip A J = clip A J i := funext y
    unfold v
    rw [sub_vecMul,r]
    simp [Star.unitVec]
    exact sub_self _
  have k : clip A J *ᵥ v = 0 := by
    rw [← neg_neg (clip A J),← Star.transposed (clip_alt a J),neg_mulVec,
      mulVec_transpose,z,neg_zero]
  have r : mv A v j = mv (clip A J) v j :=
    mv_congr h (fun l g => by simp [clip,hj,g])
  exact r.trans (congrFun k _)

end
end FastLDMI.Odd
