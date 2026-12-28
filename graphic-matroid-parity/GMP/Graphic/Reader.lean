import GMP.Graphic.Route

/-!
# Original-coordinate readers and top-level contributions

The active coordinate of the terminal can be recovered by the
corresponding row of the inverse elementary substitutions. Existence
of a usable original index is obtained by taking a nonzero term
in a scalar product.
-/

namespace GMP.Graphic.Shell

open Matrix

variable {A : Type} {H K : Shell A} {e : A} {f j : ℤ} {v : Vec H.I}

def Final (H : Shell A) (e : A) : Prop :=
  ∀ i, H.rep e i ≠ 0 → H.t ≤ H.level i ∨ H.day-H.t ≤ H.level i

theorem at_bottom (p : Route e H K) (h : K.Final e) : H.ReadsLow e :=
  p.reads (reads_last h)

section
variable [Fintype A]

theorem exists_reader (c : Vec A) (extract : c ⬝ᵥ H.beta = H.w H.terminal)
    (location : ∀ i, c i ≠ 0 → H.beta i ≠ 0 →
      ∃ P : Shell A, Nonempty (Route i H P) ∧ P.Final i) :
    ∃ e, H.Reader e ∧ c e ≠ 0 := by
  have hz : (∑ i, c i * H.beta i) ≠ 0 := by
    change c ⬝ᵥ H.beta ≠ 0
    rw [extract,H.exposed.unit]
    exact one_ne_zero
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hi
  obtain ⟨P,⟨route⟩,endAt⟩ := location i a b
  exact ⟨i, ⟨bit_one b, at_bottom route endAt⟩,a⟩

theorem of_dual (c : Vec A) (extract : c ᵥ* H.rep = Pi.single H.terminal 1)
    (location : ∀ i, c i ≠ 0 → H.beta i ≠ 0 →
      ∃ P : Shell A, Nonempty (Route i H P) ∧ P.Final i) :
    ∃ e, H.Reader e ∧ c e ≠ 0 := by
  apply exists_reader c _ location
  rw [beta,out,dotProduct_mulVec,extract,single_dotProduct,one_mul]

end

def slice (H : Shell A) (j : ℤ) (u : Vec H.I) : Vec H.I :=
  fun i => if H.level i = j then u i else 0

def exposure (H : Shell A) := H.out (H.slice H.t H.w)

/-- Only the component at the complementary level can contribute
to an ordinary physical contact. -/
theorem at_level {d : Vec H.I} (top : Below H.level j v) (floor : Above H.level j d) :
    d ⬝ᵥ v = d ⬝ᵥ H.slice j v := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d i = 0
  · simp [h]
  by_cases e : H.level i = j
  · simp [slice,e]
  · have := floor i h
    simp [slice,e,top i (by omega)]

theorem Valid.slice_eq (ok : H.Valid f v)
    (h₁ : H.day-f < j) (h₂ : Below H.level j v) :
    H.slice j v =
      if H.t = j then v H.terminal • H.slice H.t H.w else 0 := by
  funext i
  by_cases h : H.level i = j
  · simp only [slice,h,ite_true,ok.boundary h₁ h₂ i h]
    split <;> simp_all only [slice,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,ite_true]
  · by_cases e : H.t = j <;> simp [slice,e,h]

theorem Valid.read_slice (ok : H.Valid f v)
    (reader : H.Reader e) (hi : H.t < f)
    (h₁ : H.day-f < j) (h₂ : Below H.level j v) (eq : H.t = j) :
    H.out (H.slice j v) = H.out v e • H.exposure := by
  rw [ok.slice_eq h₁ h₂,reader.get hi (h₁.trans_eq eq.symm) ok]
  simp only [eq,ite_true]
  simp only [out,exposure,mulVec_smul,eq]

end GMP.Graphic.Shell
