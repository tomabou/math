import Rank2.FiniteHeight.List

/-! Integral expressions can be put in the finite lists without
increasing the original weight or changing their value. -/
set_option autoImplicit false
namespace Rank2.Synth.FiniteHeight
variable {K : Type} [Field K] {x : ℕ → K} {d b i j : ℕ} {y z : K} {s t : Tm}

def Has (x : ℕ → K) (d b w : ℕ) (y : K) :=
  ∃ t ∈ terms d b, t.light = true ∧ t.weight ≤ w ∧ t.eval x = y

theorem Has.zero : Has x d b i 0 := ⟨.zero,zero_mem ..,rfl,Nat.zero_le _,rfl⟩
theorem Has.one : Has x d b i 1 := ⟨.one,one_mem ..,rfl,Nat.zero_le _,rfl⟩

theorem Has.neg (h : Has x d b i y) : Has x d b i (-y) := by
  obtain ⟨t,ht,hl,hw,rfl⟩ := h
  obtain ⟨u,hu,rfl|rfl⟩ := mem_signed.mp ht
  · exact ⟨.neg t,mem_signed.mpr ⟨t,hu,Or.inr rfl⟩,hl,hw,rfl⟩
  exact ⟨u,mem_terms hu,hl,hw,by simp [Tm.eval]⟩

theorem Has.add (h : Has x d b i y) (k : Has x d b j z) :
    Has x d (b+1) (max i j+1) (y+z) := by
  obtain ⟨s,hs,hl,hw,rfl⟩ := h
  obtain ⟨t,ht,hm,hv,rfl⟩ := k
  exact ⟨.add s t,add_mem hs ht,by simp [Tm.light,hl,hm],Nat.succ_le_succ
    (max_le_max hw hv),rfl⟩

theorem Has.mul (h : Has x d b i y) (k : Has x d b j z) (hb : i+j ≤ b+1) :
    Has x d (b+1) (i+j) (y*z) := by
  obtain ⟨s,hs,hl,hw,rfl⟩ := h
  obtain ⟨t,ht,hm,hv,rfl⟩ := k
  have hst := Nat.add_le_add hw hv
  exact ⟨.mul s t,mul_mem hs ht (hst.trans hb),by simp [Tm.light,hl,hm],hst,rfl⟩

def UnitOrZero (y : K) := y = 0 ∨ y = 1 ∨ y = -1

theorem UnitOrZero.neg (h : UnitOrZero y) : UnitOrZero (-y) := by
  rcases h with h|h|h <;> simp [UnitOrZero,h]

theorem UnitOrZero.mul (h : UnitOrZero y) (k : UnitOrZero z) : UnitOrZero (y*z) := by
  rcases h with h|h|h
  · simp [UnitOrZero,h]
  · rwa [h,one_mul]
  rw [h,neg_one_mul];exact k.neg

theorem zero_weight (hl : t.light = true) (hw : t.weight = 0) :
    UnitOrZero (t.eval x) := by
  induction t with
  | zero => exact Or.inl rfl
  | one => exact Or.inr (Or.inl rfl)
  | neg t ih => exact (ih hl hw).neg
  | mul s t ih jh =>
    simp only [Tm.light,Bool.and_eq_true] at hl
    simp only [Tm.weight,Nat.add_eq_zero_iff] at hw
    exact (ih hl.1 hw.1).mul (jh hl.2 hw.2)
  | var i => simp [Tm.weight] at hw
  | add _ _ => simp [Tm.weight] at hw
  | inv _ => simp [Tm.light] at hl

theorem Has.scale (h : Has x d b i y) (k : UnitOrZero z) : Has x d b i (y*z) := by
  rcases k with k|k|k
  · rw [k,mul_zero];exact zero
  · rwa [k,mul_one]
  rw [k,mul_neg_one];exact h.neg

theorem normalize (hx : ∀ i, d ≤ i → x i = 0) (hl : t.light = true) (hw : t.weight ≤ b) :
    Has x d b t.weight (t.eval x) := by
  induction t generalizing b with
  | zero => exact Has.zero
  | one => exact Has.one
  | var i =>
    by_cases hi : i < d
    · exact ⟨.var i,var_mem hi hw,rfl,le_rfl,rfl⟩
    rw [Tm.eval,hx i (by omega)]
    exact Has.zero
  | neg t ih => exact (ih hl hw).neg
  | inv _ => simp [Tm.light] at hl
  | add s t ih jh =>
    simp only [Tm.light,Bool.and_eq_true] at hl
    rw [Tm.weight] at hw
    cases b with
    | zero => omega
    | succ b => exact (ih (b:=b) hl.1 (by omega)).add (jh hl.2 (by omega))
  | mul s t ih jh =>
    simp only [Tm.light,Bool.and_eq_true] at hl
    rw [Tm.weight] at hw ⊢
    rw [Tm.eval]
    by_cases hs : s.weight = 0
    · rw [hs,zero_add,mul_comm]
      exact (jh hl.2 (by omega)).scale (zero_weight hl.1 hs)
    by_cases ht : t.weight = 0
    · rw [ht,add_zero]
      exact (ih hl.1 (by omega)).scale (zero_weight hl.2 ht)
    cases b with
    | zero => omega
    | succ b => exact (ih (b:=b) hl.1 (by omega)).mul (jh hl.2 (by omega)) hw

theorem represent (hx : ∀ i, d ≤ i → x i = 0) (h : Integral x b y) :
    Has x d b b y := by
  obtain ⟨t,ht,hw,rfl⟩ := h
  obtain ⟨s,hs,hl,hv,he⟩ := normalize hx ht hw
  exact ⟨s,hs,hl,hv.trans hw,he⟩

end Rank2.Synth.FiniteHeight
