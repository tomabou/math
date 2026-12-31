import Rank2.Forest.Sherman

/-! Swapping one labeled basis column is a rank-one change. A nonzero
coordinate of the incoming column supplies its Sherman–Morrison pivot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame
open Matrix

variable {I J K : Type} [Field K] [Fintype I] [DecidableEq I]
    {M : Matrix I J K} {L : Labels I J} {F : Data I J K}
    {i : I} {j : J ⊕ I}

def difference (M : Matrix I J K) (L : Labels I J) (i : I) (j : J ⊕ I) :=
  vector M j - vector M (L i)

def exchange (M : Matrix I J K) (F : Data I J K) (i : I) (j : J ⊕ I) :=
  step (Function.update F.labels i j) F (difference M F.labels i j) (special i) 0

omit [Fintype I] in
theorem replaced (M : Matrix I J K) (L : Labels I J) (i : I) (j : J ⊕ I) :
    basis M (Function.update L i j) = basis M L + difference M L i j * special i := by
  ext u v
  rw [Matrix.add_apply,mul_unit]
  by_cases h : v = i
  · subst v
    simp [basis,special,difference,vector]
  · simp [basis,special,h]

theorem exchange_divisor (h : Valid M F) (i : I) (j : J ⊕ I) :
    divisor (F.left * difference M F.labels i j) (special i) =
      (F.left * vector M j) i () := by
  rw [divisor,special_mul,difference,Matrix.mul_sub,h.current,Space.atRow_apply,Matrix.sub_apply]
  simp [basisCol,special]
theorem Valid.exchange (h : Valid M F) (hp : (F.left * vector M j) i () ≠ 0) :
    Valid M (Frame.exchange M F i j) := by
  have hn : divisor (F.left * difference M F.labels i j) (special i) ≠ 0 := by
    rwa [exchange_divisor h]
  have he : basis (M + difference M F.labels i j * (0 : Matrix Unit J K))
      (Function.update F.labels i j) =
      basis M F.labels + difference M F.labels i j * special i := by
    rw [Matrix.mul_zero,add_zero,replaced]
  unfold Frame.exchange
  simpa only [Matrix.mul_zero,add_zero] using h.step he hn

theorem Valid.insert (h : Valid M F) {c : J} (hc : F.rows i c ≠ 0) :
    Valid M (Frame.exchange M F i (.inl c)) := by
  apply h.exchange
  rw [vector_real,atCol,← Space.cols_mul,h.coordinates]
  exact hc

theorem Valid.unit (h : Valid M F) {c : I} (hc : F.left i c ≠ 0) :
    Valid M (Frame.exchange M F i (.inr c)) := by
  apply h.exchange
  rw [vector_unit,mul_basisCol]
  exact hc

def Candidate (F : Data I J K) (i : I) (j : J) :=
  (F.labels i).isLeft = false ∧ F.rows i j ≠ 0

omit [Fintype I] [DecidableEq I] in
theorem can_insert (h : ¬Full F) : ∃ i j, Candidate F i j := by
  unfold Full at h
  push Not at h
  obtain ⟨i,hi,j,hj⟩ := h
  exact ⟨i,j,hi,hj⟩

theorem improved {c : J} (h : Candidate F i c) :
    count (exchange M F i (.inl c)).labels = count F.labels + 1 := by
  simpa [exchange,step,h.1] using count_update F.labels i (.inl c)

end Rank2.Forest.Frame
