import Rank2.Forest.ColumnSets
import Rank2.Trim

/-! Lifting a pivot from selected columns of the input. The final inverse
is extended by zero. There is no multiplication of approximate inverses
or repetition of a height estimate from one panel to the next. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Thin
open Matrix Elim

variable {I J K : Type} [Field K] [Fintype I] [DecidableEq J]
    {M : Matrix I J K} {S T : Finset J} {r : ℕ} {P : Matrix S I K}

def selected (S : Finset J) (flags : S × I → Bool) :=
  (nonzero flags).image (elem S)

theorem select_valid {flags : S × I → Bool}
    (h : Pivot (cols M S) r P) (hf : Pattern P flags) :
    (selected S flags).card ≤ Fintype.card I ∧ Covers M (selected S flags) S := by
  obtain ⟨f,q,h⟩ := h
  constructor
  · rw [selected,Finset.card_image_of_injective _ Subtype.val_injective,nonzero_size h hf]
    simpa using Fintype.card_le_of_embedding f
  obtain ⟨D,hd⟩ := Space.pivot_hits h
  let T := selected S flags
  have hm (i : Fin r) : (q i).val ∈ T := Finset.mem_image.mpr
    ⟨q i,(pattern_exact h hf _).mpr ⟨i,rfl⟩,rfl⟩
  let e : Fin r → T := fun i => ⟨_,hm i⟩
  let E : Matrix T (Fin r) K := (1 : Matrix T T K).submatrix id e
  have he : cols M T * E = (cols M S).submatrix id q := by
    unfold E
    rw [← Space.cols_mul,Matrix.mul_one]
    rfl
  intro j hj
  let c : Unit → S := fun _ => ⟨j,hj⟩
  refine ⟨E * D.submatrix id c,?_⟩
  change cols M T * (E * _) = _
  rw [← Matrix.mul_assoc,he,← Space.cols_mul,hd]
  rfl

variable [Fintype J]

def inclusion (S : Finset J) : S ↪ J := ⟨elem S,Subtype.val_injective⟩

def inject (S : Finset J) (P : Matrix S I K) :=
  MM.pad (inclusion S) (Function.Embedding.refl I) P

omit [Fintype I] [DecidableEq J] [Fintype J] in
@[simp] theorem injected (P : Matrix S I K) (i : S) (j : I) :
    inject S P i.val j = P i j :=
  MM.pad_up (inclusion S) (Function.Embedding.refl I) P i j

omit [Fintype I] [DecidableEq J] [Fintype J] in
theorem off (P : Matrix S I K) {i : J} (hi : i ∉ S) (j : I) :
    inject S P i j = 0 := by
  have he : i ∉ Set.range (inclusion S) := by
    rintro ⟨r,rfl⟩
    exact hi r.property
  simp [inject,MM.pad,MM.slot_out _ _ _ he]

theorem mul_inject (M : Matrix I J K) (S : Finset J) (P : Matrix S I K) :
    M * inject S P = cols M S * P := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (inclusion S) (inclusion S).injective
  · intro k hk
    have he : k ∉ S := fun hm => hk ⟨⟨k,hm⟩,rfl⟩
    rw [off P he,mul_zero]
  · intro k
    change _ = M i k.val * inject S P k.val j
    rw [injected]
    rfl
theorem pivot_inject (h : Pivot (cols M S) r P) (hc : Covers M S Finset.univ) :
    Pivot M r (inject S P) := by
  obtain ⟨f,q,h⟩ := h
  refine ⟨f,q.trans (inclusion S),?_,?_,?_,?_⟩
  · intro j hj i
    by_cases he : j ∈ S
    · let k : S := ⟨j,he⟩
      have hk : k ∉ Set.range q := by
        rintro ⟨l,hl⟩
        exact hj ⟨l,congrArg Subtype.val hl⟩
      exact (injected P k i).trans (h.offRow k hk i)
    · exact off P he i
  · intro i hi j
    by_cases he : j ∈ S
    · let k : S := ⟨j,he⟩
      exact (injected P k i).trans (h.offCol i hi k)
    · exact off P he i
  · rw [mul_inject,h.onRows]
  · obtain ⟨D,hd⟩ := hc.hits
    change cols M S * D = M at hd
    rw [mul_inject]
    have hx : cols M S * P * (cols M S * D) = M := by
      rw [← Matrix.mul_assoc,h.exact,hd]
    rw [hd] at hx
    exact hx

end Rank2.Forest.Thin
