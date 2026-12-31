import Rank2.Forest.Oriented

/-! One linear equation per vertex and one per edge. These sparse tests
suffice for the internal rank-two obstruction, and a failing equation is
immediately a failing one- or two-point restriction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tree
open Rank2.Internal

variable {m : ℕ} {K H : Type} [Field K] {B : Support m} {i : Fin m}
    {a : Left m K} {C : Mid m K} {b d : Right m K} {R : H → Right m K}
    {T : Tree B}

structure Fits (T : Tree B) (a : Left m K) (C : Mid m K) (b : Right m K) : Prop where
  point : ∀ i, B i = true → direct a b i = 0
  edge : ∀ i, B i = true → i ≠ T.root → mixed a C b (T.parent i) i = 0

theorem fits_of_local (T : Tree B) (h : Local a C b B) : T.Fits a C b :=
  ⟨fun i hi => (h.single i hi).first, fun i hi hn =>
    (h.pair _ i (T.edge_ne hi hn) (T.stays i hi) hi).ij⟩

theorem Oriented.predicted_fits (h : T.Oriented C b) :
    T.Fits (T.predicted C b) C b := by
  constructor
  · intro i hi
    rw [direct,T.predicted_row C b hi,Matrix.smul_mul,Matrix.smul_apply,
      smul_eq_mul,← wedge,wedge_self,mul_zero]
  · exact fun _ hi hn => T.predicted_edge h hi hn

theorem Oriented.step (h : T.Oriented C b) (hl : Live B b)
    (hi : B i = true) (hn : i ≠ T.root)
    {x : K} (hx : row a (T.parent i) = x • row (T.predicted C b) (T.parent i))
    (hd : direct a b i = 0) (he : mixed a C b (T.parent i) i = 0) :
    row a i = x • row (T.predicted C b) i := by
  obtain ⟨y,hy⟩ := (kernel (hl i hi)).mp hd
  rw [T.predicted_row _ _ (T.stays i hi),smul_smul] at hx
  rw [mixed,hit_scale hx,hit_scale hy] at he
  have ey : y = x * T.weight C b i := by
    apply mul_right_cancel₀ (h i hi hn).2
    rw [eq_neg_of_add_eq_zero_right he,T.weight_step _ _ hi hn,ratio,
      mul_assoc x,mul_assoc x, mul_assoc (T.weight _ _ _),div_mul_cancel₀ _ (h i hi hn).2]
    ring
  rw [hy,ey,T.predicted_row _ _ hi,smul_smul]

theorem Oriented.predict_of_fits (h : T.Oriented C b) (hl : Live B b)
    (hf : T.Fits a C b) :
    ∃ x : K, ∀ i, B i = true → row a i = x • row (T.predicted C b) i := by
  obtain ⟨x,hx⟩ := (kernel (hl _ T.mem)).mp (hf.point _ T.mem)
  refine ⟨x,T.descend (P := fun i => row a i = x • row (T.predicted C b) i) ?_ ?_⟩
  · rw [T.predicted_row _ _ T.mem,T.weight_root,one_smul,hx]
  · exact fun i hi hn hp => h.step hl hi hn hp (hf.point i hi) (hf.edge i hi hn)

theorem Oriented.probe_line (h : T.Oriented C b) (hl : Live B b)
    (hf : T.Fits (T.predicted C b) C d) :
    ∃ x : K, ∀ i, B i = true → col d i = x • col b i := by
  have line (i : Fin m) (hi : B i = true) : ∃ x : K, col d i = x • col b i := by
    exact (parallel (hl i hi)).mp
      ((same_kernel (T.active h hl i hi).1 (hl i hi) (h.predicted_fits.point i hi)).mp
        (hf.point i hi))
  obtain ⟨x,hx⟩ := line T.root T.mem
  refine ⟨x,T.descend (P := fun i => col d i = x • col b i) hx ?_⟩
  intro i hi hn hp
  obtain ⟨y,hy⟩ := line i hi
  have e := hf.edge i hi hn
  have e' := h.predicted_fits.edge i hi hn
  have en : hit (T.predicted C b) C b (T.parent i) i ≠ 0 := by
    rw [hit_scale (T.predicted_row _ _ (T.stays i hi))]
    exact mul_ne_zero (T.weight_ne h _ (T.stays i hi)) (h i hi hn).1
  rw [mixed] at e'
  rw [mixed,hit_column _ _ _ hy,hit_column _ _ _ hp,eq_neg_of_add_eq_zero_right e',
    mul_neg,← sub_eq_add_neg,sub_eq_zero] at e
  rw [hy,mul_right_cancel₀ en e]

theorem Oriented.precheck_sparse (h : T.Oriented C b) (hl : Live B b) (he : RankTwo B R) :
    ∃ c, ¬ T.Fits (T.predicted C b) C (R c) := by
  by_contra! hn
  exact (OnLine.noRankTwo (fun c => h.probe_line hl (hn c))) he

/-- A failed test can be located by one scan of the tree. -/
theorem failed_fits (h : ¬ T.Fits a C b) :
    ∃ i, B i = true ∧
      (direct a b i ≠ 0 ∨ (i ≠ T.root ∧ mixed a C b (T.parent i) i ≠ 0)) := by
  by_contra! hn
  exact h ⟨fun i hi => (hn i hi).1,fun i hi hne => (hn i hi).2 hne⟩

end Rank2.Forest.Tree
