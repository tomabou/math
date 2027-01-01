module

public import Delta.Compress

/-! Rewriting one child search as a parent search with the other side fixed. -/
@[expose] public section

namespace Delta
open Matrix Polynomial Sum Function Mode Finset
noncomputable section

variable {E I J F : Type*} [Field F]

def glue (e : I ⊕ J ≃ E) (σ : I → Mode) (τ : J → Mode) : E → Mode :=
  Sum.elim σ τ ∘ e.symm

def rev (e : I ⊕ J ≃ E) : J ⊕ I ≃ E := (Equiv.sumComm J I).trans e

@[simp] theorem glue_l (e : I ⊕ J ≃ E) (σ τ) (i : I) : glue e σ τ (e (inl i)) = σ i := by
  simp [glue]
@[simp] theorem glue_r (e : I ⊕ J ≃ E) (σ τ) (j : J) : glue e σ τ (e (inr j)) = τ j := by
  simp [glue]

theorem glue_rev (e : I ⊕ J ≃ E) (σ τ) : glue (rev e) τ σ = glue e σ τ := by
  funext i
  unfold glue rev
  simp only [Function.comp_apply,Equiv.symm_trans_apply]
  cases e.symm i <;> rfl

theorem glue_star (e : I ⊕ J ≃ E) : glue e star star = star := by
  funext i
  obtain ⟨i|i,rfl⟩ := e.surjective i <;> simp [star,glue]

variable [DecidableEq E] [DecidableEq I] [DecidableEq J]

theorem glue_done (e : I ⊕ J ≃ E) (U : Finset I) (V : Finset J) :
    glue e (done U) (done V) = done ((U.disjSum V).map e.toEmbedding) := by
  funext i
  obtain ⟨i|i,rfl⟩ := e.surjective i <;> simp [done,glue]

omit [DecidableEq I] in
theorem glue_update (e : I ⊕ J ≃ E) (σ τ) (j : J) (m : Mode) :
    glue e σ (update τ j m) = update (glue e σ τ) (e (inr j)) m := by
  funext i
  obtain ⟨i|i,rfl⟩ := e.surjective i <;> simp [update_apply]

def interleave (e : I ⊕ J ≃ E) : Pair I ⊕ Pair J ≃ Pair E :=
  (Equiv.sumSumSumComm I I J J).trans (Equiv.sumCongr e e)

def upper (e : I ⊕ J ≃ E) (A : Matrix (Pair E) (Pair E) F[X]) :=
  A.submatrix (interleave e ∘ inl) (interleave e)

def lower (e : I ⊕ J ≃ E) (A : Matrix (Pair E) (Pair E) F[X]) :=
  A.submatrix (interleave e ∘ inr) (interleave e)

def fixed (e : I ⊕ J ≃ E) (A B : Matrix (Pair E) (Pair E) F[X]) (σ : I → Mode) :=
  pick (upper e A) (upper e B) σ

variable [Fintype I] [Fintype J] [Fintype E]

theorem linked_eq (e : I ⊕ J ≃ E) (A B : Matrix (Pair E) (Pair E) F[X])
    (σ : I → Mode) (τ : J → Mode) :
    linked (fixed e A B σ) (lower e A) (lower e B) τ = orderOf A B (glue e σ τ) := by
  have hl (a : Pair I) :
      glue e σ τ (key (interleave e (inl a))) = σ (key a) := by
    cases a <;> exact glue_l _ _ _ _
  have hr (a : Pair J) :
      glue e σ τ (key (interleave e (inr a))) = τ (key a) := by
    cases a <;> exact glue_r _ _ _ _
  have he : stacked (fixed e A B σ) (lower e A) (lower e B) τ =
      (pick A B (glue e σ τ)).submatrix (interleave e) (interleave e) := by
    ext (a|a) j : 1 <;> simp only [stacked, fixed, fromRows_apply_inl, fromRows_apply_inr,
      upper,lower,pick,of_apply,submatrix_apply,hl,hr,Function.comp_apply]
  rw [linked, he, det_submatrix_equiv_self]
  rfl

theorem linked_step (e : I ⊕ J ≃ E) {A B : Matrix (Pair E) (Pair E) F[X]}
    (h : StepOK (orderOf A B)) (σ : I → Mode) :
    StepOK (linked (fixed e A B σ) (lower e A) (lower e B)) := by
  intro τ j hj
  rw [linked_eq,linked_eq,linked_eq,glue_update,glue_update]
  exact h _ _ (by rw [glue_r,hj])

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem Ready.finite {A B : Matrix (Pair E) (Pair E) F[X]} (h : Ready A B)
    {σ : E → Mode} (hle : orderOf A B σ ≤ orderOf A B star) : orderOf A B σ ≠ ⊤ :=
  ne_top_of_le_ne_top (ord_ne_top.mpr h.1) hle

theorem linked_nonzero (e : I ⊕ J ≃ E) {A B : Matrix (Pair E) (Pair E) F[X]}
    (h : Ready A B) (σ : I → Mode)
    (hle : orderOf A B (glue e σ star) ≤ orderOf A B star) :
    (stacked (fixed e A B σ) (lower e A) (lower e B) star).det ≠ 0 := by
  rw [← ord_ne_top]
  change linked _ _ _ _ ≠ ⊤
  rw [linked_eq]
  exact h.finite hle

end
end Delta
