import Rank2.Forest.Tree

/-!
# Predicted rows and internal exclusion
The equations below are scalar coefficient equations, so all the scaling
arguments work in arbitrary characteristic.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K H : Type} [Field K] {s B : Support m} {i j : Fin m}
    {a a' : Left m K} {C : Mid m K} {b b' : Right m K} {R : H → Right m K}

theorem local_rescale (h : Local a C b s) (hs : Inside B s) {x y : K}
    (ha : ∀ i, B i = true → row a' i = x • row a i)
    (hb : ∀ i, B i = true → col b' i = y • col b i) : Local a' C b' B := by
  constructor
  · intro i hi
    obtain ⟨h1,h2⟩ := h.single i (hs i hi)
    constructor
    · rw [direct,ha i hi,hb i hi,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,← direct,h1,mul_zero,mul_zero]
    · rw [hit,ha i hi,hb i hi,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,← hit,h2,mul_zero,mul_zero]
  · intro i j hij hi hj
    obtain ⟨h1,h2,h3,h4⟩ := h.pair i j hij (hs i hi) (hs j hj)
    constructor
    all_goals
      simp only [mixed,cubic,quartic,hit,triple,quadruple,ha i hi,ha j hj,hb i hi,hb j hj,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,← mul_add] at *
      first
      | rw [h1,mul_zero,mul_zero]
      | rw [h2,mul_zero,mul_zero]
      | rw [h3,mul_zero,mul_zero]
      | rw [h4,mul_zero,mul_zero]

namespace Tree
variable {T : Tree B}

theorem Linked.all {i : Fin m} (h : T.Linked C R) (hs : Inside B s)
    (ht : Tests s a C b R) (hi : B i = true) (ha : row a i ≠ 0) :
    ∀ j, B j = true → row a j ≠ 0 := by
  have root : row a T.root ≠ 0 := by
    refine T.ascend (P := fun u => row a u ≠ 0) ?_ i hi ha
    intro j hj hn
    exact ht.propagate (hs j hj) (hs _ (T.stays j hj)) (Or.inl (h _ hj hn).2.2)
  refine T.descend (P := fun u => row a u ≠ 0) root ?_
  intro j hj hn
  exact ht.propagate (hs _ (T.stays j hj)) (hs j hj) (Or.inl (h _ hj hn).2.1)

theorem Linked.oriented (h : T.Linked C R) (hs : Inside B s) (ht : Tests s a C b R)
    (ha : ∀ i, B i = true → row a i ≠ 0) : T.Oriented C b := by
  intro i hi hn
  have hp := T.stays i hi
  have he := h i hi hn
  exact ⟨ht.nonzero (hs _ hp) (hs i hi) (Or.inl he.2.1) (ha _ hp),
    ht.nonzero (hs i hi) (hs _ hp) (Or.inl he.2.2) (ha i hi)⟩

theorem Linked.line (h : T.Linked C R) (hs : Inside B s) (ht : Tests s a C b R)
    (ha : ∀ i, B i = true → row a i ≠ 0) (c : H) :
    ∃ x : K, ∀ i, B i = true → col (R c) i = x • col b i := by
  obtain ⟨x,hx⟩ := ht.column (hs _ T.mem) (ha _ T.mem) c
  refine ⟨x,T.descend (P := fun j => col (R c) j = x • col b j) hx ?_⟩
  intro i hi hn hparent
  have hp := T.stays i hi
  have he := h i hi hn
  exact ht.common (hs _ hp) (hs i hi) he.1 (Or.inl he.2.1) (ha _ hp) c hparent

theorem Oriented.unique (h : T.Oriented C b) (hs : Inside B s)
    (ht : Tests s a C b R) {x : K}
    (hx : row a T.root = x • perp (col b T.root)) :
    ∀ i, B i = true → row a i = x • row (T.predicted C b) i := by
  refine T.descend (P := fun j => row a j = x • row (T.predicted C b) j) ?_ ?_
  · rw [T.predicted_row C b T.mem,T.weight_root,one_smul,hx]
  intro i hi hn ih
  have hp := T.stays i hi
  have ni : T.parent i ≠ i := by
    intro e
    have ee := T.up i hi hn
    rw [e] at ee
    omega
  obtain ⟨y,hy⟩ := ht.kernel_row (hs i hi)
  rw [T.predicted_row C b hp,smul_smul] at ih
  have eq := (ht.main.pair _ _ ni (hs _ hp) (hs i hi)).ij
  rw [mixed,hit_scale ih,hit_scale hy] at eq
  have ey : y = x * T.weight C b i := by
    apply mul_right_cancel₀ (h i hi hn).2
    rw [eq_neg_of_add_eq_zero_right eq,T.weight_step _ _ hi hn,ratio,
      mul_assoc x,mul_assoc x, mul_assoc (T.weight _ _ _),div_mul_cancel₀ _ (h i hi hn).2]
    ring
  rw [hy,ey,T.predicted_row _ _ hi, smul_smul]

theorem Linked.row_line (h : T.Linked C R) (hs : Inside B s) (ht : Tests s a C b R)
    (ha : ∀ i, B i = true → row a i ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ ∀ i, B i = true → row a i = x • row (T.predicted C b) i := by
  obtain ⟨x,hx,he⟩ := ht.kernel_row_ne (hs _ T.mem) (ha _ T.mem)
  exact ⟨x,hx,(h.oriented hs ht ha).unique hs ht he⟩

/-- An arbitrary passing row lies on the predicted line, including
the case when the tree is incapable of any nonzero assignment. -/
theorem Linked.predict (h : T.Linked C R) (hs : Inside B s) (ht : Tests s a C b R) :
    ∃ x : K, ∀ i, B i = true → row a i = x • row (T.predicted C b) i := by
  by_cases ha : ∃ i, B i = true ∧ row a i ≠ 0
  · obtain ⟨i,hi,hne⟩ := ha
    obtain ⟨x,_,hx⟩ := h.row_line hs ht (h.all hs ht hi hne)
    exact ⟨x,hx⟩
  · push Not at ha
    exact ⟨0,fun i hi => by rw [ha i hi,zero_smul]⟩

theorem Linked.local_main (h : T.Linked C R) (hs : Inside B s) (ht : Tests s a C b R)
    (ha : ∀ i, B i = true → row a i ≠ 0) : Local (T.predicted C b) C b B := by
  obtain ⟨x,hx,he⟩ := h.row_line hs ht ha
  refine local_rescale ht.main hs (x := x⁻¹) (y := 1) ?_ (by simp)
  intro i hi
  rw [he i hi,inv_smul_smul₀ hx]

/-- One actual probe on which the predicted row fails excludes the whole tree. -/
theorem Linked.exclude (h : T.Linked C R) (hs : Inside B s) (ht : Tests s a C b R)
    (c : H) (hc : ¬Local (T.predicted C b) C (R c) B) :
    ∀ i, B i = true → row a i = 0 := by
  intro i hi
  by_contra he
  obtain ⟨x,hx,eq⟩ := h.row_line hs ht (h.all hs ht hi he)
  apply hc
  refine local_rescale (ht.probes c) hs (x := x⁻¹) (y := 1) ?_ (by simp)
  intro j hj
  rw [eq j hj,inv_smul_smul₀ hx]

end Tree
end Rank2.Forest
