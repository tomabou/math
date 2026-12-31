import Rank2.Forest.Exchange

/-! The zero divisor case needs only two ordinary rank-one operations.
Keep one real column unchanged while performing the update. A nonzero
summand of the failed divisor guarantees the resulting basis is regular.
Replace the one held column by any admissible unit column. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame
open Matrix

variable {I J K : Type} [Field K] {M : Matrix I J K} {L : Labels I J} {F : Data I J K}
    {i : I} {w x : Matrix I Unit K} {v : Matrix Unit I K} {u : Matrix Unit J K}

def induced (L : Labels I J) (u : Matrix Unit J K) : Matrix Unit I K :=
  Matrix.of fun _ i => (L i).elim (fun j => u () j) (fun _ => 0)

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem basis_add (M : Matrix I J K) (L : Labels I J)
    (w : Matrix I Unit K) (u : Matrix Unit J K) :
    basis (M+w*u) L = basis M L + w * induced L u := by
  ext i j
  simp only [basis,submatrix_apply,id_eq,Matrix.add_apply,mul_unit,induced,of_apply]
  cases L j <;> simp [mul_unit]

def rankOne (F : Data I J K) (w : Matrix I Unit K) (u : Matrix Unit J K) :=
  step F.labels F w (induced F.labels u) u

theorem Valid.rankOne (h : Valid M F) (hn : divisor (F.left*w) (induced F.labels u) ≠ 0) :
    Valid (M+w*u) (Frame.rankOne F w u) :=
  h.step (basis_add ..) hn
omit [DecidableEq I] in
theorem divisor_failure (h : divisor x v = 0) : ∃ i, v () i * x i () ≠ 0 := by
  by_contra! hn
  simp [divisor,Matrix.mul_apply,hn] at h

omit [Fintype I] [DecidableEq I] in
theorem real_of_term (h : induced L u () i * x i () ≠ 0) :
    (L i).isLeft = true := by
  unfold induced at h
  simp only [of_apply] at h
  cases he : L i
  · rfl
  · simp [he] at h

def avoid (v : Matrix Unit I K) (i : I) := v - v () i • special i

omit [Fintype I] in
theorem avoid_induced (L : Labels I J) (u : Matrix Unit J K) (i c : I) :
    induced (Function.update L i (.inr c)) u = avoid (induced L u) i := by
  ext ⟨⟩ k
  by_cases h : k = i
  · subst k
    simp [avoid,induced,special]
  · simp [avoid,induced,special,h]

theorem restored (h : divisor x v = 0) (hn : v () i * x i () ≠ 0) :
    divisor x (avoid v i) ≠ 0 := by
  rw [divisor,avoid,Matrix.sub_mul,Matrix.smul_mul,special_mul,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Space.atRow_apply,← add_sub_assoc,← divisor,h,zero_sub]
  exact neg_ne_zero.mpr hn

def held (F : Data I J K) (w : Matrix I Unit K) (u : Matrix Unit J K) (i : I) :=
  step F.labels F w (avoid (induced F.labels u) i) u

def deflate (M : Matrix I J K) (F : Data I J K) (w : Matrix I Unit K)
    (u : Matrix Unit J K) (i c : I) :=
  exchange M (held F w u i) i (.inr c)
def middle (M : Matrix I J K) (F : Data I J K) (w : Matrix I Unit K)
    (u : Matrix Unit J K) (i : I) :=
  basis M F.labels + w * avoid (induced F.labels u) i

theorem Valid.middle (h : Valid M F)
    (hn : divisor (F.left*w) (avoid (induced F.labels u) i) ≠ 0) :
    (held F w u i).left * Frame.middle M F w u i = 1 ∧
    (held F w u i).left * (M+w*u) = (held F w u i).rows := by
  refine ⟨revise_inverse h.transform hn,?_⟩
  change revise (F.left*w) (avoid (induced F.labels u) i) F.left * (M+w*u) = _
  rw [revise_product,Matrix.mul_add,h.coordinates,← Matrix.mul_assoc F.left]
  rfl

theorem replacement_exists {M A : Matrix I I K} (h : A*M = 1) (i : I) :
    ∃ c, A i c ≠ 0 := by
  by_contra! hn
  have he := congrArg (fun B => B i i) h
  simp [Matrix.mul_apply,hn] at he

theorem middle_col (M : Matrix I J K) (F : Data I J K) (w : Matrix I Unit K)
    (u : Matrix Unit J K) (i : I) :
    middle M F w u i * basisCol i = vector M (F.labels i) := by
  rw [middle,Matrix.add_mul,← current,mul_basisCol]
  have hz : atCol (w * avoid (induced F.labels u) i) i = 0 := by
    ext j ⟨⟩
    simp [atCol,mul_unit,avoid,special]
  rw [hz,add_zero]

omit [Fintype I] in
theorem middle_basis (M : Matrix I J K) (F : Data I J K) (w : Matrix I Unit K)
    (u : Matrix Unit J K) (i c : I) :
    basis (M+w*u) (Function.update F.labels i (.inr c)) =
      middle M F w u i + difference M F.labels i (.inr c) * special i := by
  rw [basis_add,replaced,avoid_induced,middle,add_right_comm]
theorem Valid.deflate (h : Valid M F)
    (hn : divisor (F.left*w) (avoid (induced F.labels u) i) ≠ 0) {c : I}
    (hc : (held F w u i).left i c ≠ 0) :
    Valid (M+w*u) (Frame.deflate M F w u i c) := by
  let A := (held F w u i).left
  let z := difference M F.labels i (.inr c)
  obtain ⟨ha,hd⟩ := h.middle hn
  have hm : A * vector M (F.labels i) = basisCol i := by
    rw [← middle_col M F w u i,← Matrix.mul_assoc]
    unfold A
    rw [ha,Matrix.one_mul]
  have he : divisor (A*z) (special i) ≠ 0 := by
    rw [divisor,special_mul,Space.atRow_apply]
    unfold z difference
    rw [Matrix.mul_sub,hm,vector_unit,mul_basisCol,Matrix.sub_apply]
    simpa [basisCol,special,atCol,A] using hc
  refine ⟨?_,?_⟩
  · change revise (A*z) (special i) A * basis (M+w*u) (Function.update F.labels i (.inr c)) = 1
    rw [middle_basis]
    exact revise_inverse ha he
  · change revise (A*z) (special i) A * (M+w*u) =
      revise (A*z) (special i) ((held F w u i).rows + A*z*0)
    rw [revise_product,Matrix.mul_zero,add_zero,← hd]

end Rank2.Forest.Frame
