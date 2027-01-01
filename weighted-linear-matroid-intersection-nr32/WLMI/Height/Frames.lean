import WLMI.Height.Minors

/-!
# Projective control of dense and factored updates

A gauge supplies an integral coordinate bound. Its multiplication loss can be
zero for the rational field or positive for a power basis. There is no
ordering assumption on the coefficient field. Prices are separate reals.
-/
noncomputable section

namespace WLMI.Height
open Finset Matrix Function
open WLMI.Flag

variable {K ι κ α β γ : Type} [Field K]
  [Fintype ι] [DecidableEq ι] {b l : ℕ}

/-- The inclusive coordinate bit budget for an integral element. -/
structure Gauge (K : Type) [Field K] where
  short : ℕ → K → Prop
  loss : ℕ
  mono : ∀ {a b x}, a ≤ b → short a x → short b x
  zero : ∀ b, short b 0
  one : short 0 1
  neg : ∀ {b x}, short b x → short b (-x)
  plus : ∀ {b x y}, short b x → short b y → short (b+1) (x+y)
  times : ∀ {a b x y}, short a x → short b y → short (a+b+loss) (x*y)

/-- Uniform projective height. The multiplier itself need not be short. -/
def Frame (g : Gauge K) (A : Matrix ι α K) (b : ℕ) : Prop :=
  ∃ d : K, d ≠ 0 ∧ ∀ f, g.short b (d * num A f)

/-- All coordinates have one nonzero short denominator and short numerators. -/
def Table (g : Gauge K) (A : Matrix ι α K) (b : ℕ) : Prop :=
  ∃ d : K, d ≠ 0 ∧ g.short b d ∧ ∀ i e, g.short b (d * A i e)

/-- Over the rationals integral elements are ordinary integers. -/
def rational : Gauge ℚ where
  short b x := ∃ z : ℤ, |z| ≤ 2^b ∧ x = (z : ℚ)
  loss := 0
  mono := by
    rintro a b x hab ⟨z,hz,he⟩
    exact ⟨z,hz.trans (pow_le_pow_right₀ (by decide) hab),he⟩
  zero := fun _ => ⟨0,by simp,by simp⟩
  one := ⟨1,by simp,by simp⟩
  neg := by
    rintro _ _ ⟨z,hz,rfl⟩
    exact ⟨-z,by rw [abs_neg]; exact hz,(Int.cast_neg _).symm⟩
  plus := by
    rintro b _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,(abs_add_le z w).trans ((add_le_add hz hw).trans_eq
      (by rw [pow_succ,mul_two])),(Int.cast_add ..).symm⟩
  times := by
    rintro a b _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨z*w,?_,(Int.cast_mul ..).symm⟩
    rw [abs_mul,add_zero,pow_add]
    exact mul_le_mul hz hw (abs_nonneg _) (by positivity)

theorem rational_frame (A : Matrix ι α ℚ) : Frame rational A b ↔ Bound A b := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem rational_table (A : Matrix ι α ℚ) : Table rational A b ↔ Entries A b := by
  constructor
  · rintro ⟨d,hd,⟨z,hz,rfl⟩,he⟩
    exact ⟨z,by exact_mod_cast hd,hz,he⟩
  · rintro ⟨z,hz,hb,he⟩
    exact ⟨(z:ℚ),by exact_mod_cast hz,⟨z,hb,rfl⟩,he⟩

variable {g : Gauge K} {A : Matrix ι α K}

theorem Frame.mono (h : Frame g A b) (hle : b ≤ l) : Frame g A l := by
  obtain ⟨d,hd,hm⟩ := h
  exact ⟨d,hd,fun f => g.mono hle (hm f)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Table.select (h : Table g A b) (e : β → α) :
    Table g (A.submatrix id e) b := by
  obtain ⟨d,hd,hb,hm⟩ := h
  exact ⟨d,hd,hb,fun i j => hm i (e j)⟩

theorem Frame.select (h : Frame g A b) (e : β → α) :
    Frame g (A.submatrix id e) b := by
  obtain ⟨d,hd,hm⟩ := h
  exact ⟨d,hd,fun f => hm (e ∘ f)⟩

theorem Frame.relabel [Fintype κ] [DecidableEq κ] (h : Frame g A b)
    (e : κ ≃ ι) (u : β → α) : Frame g (A.submatrix e u) b := by
  obtain ⟨d,hd,hm⟩ := h
  refine ⟨d,hd,fun f => ?_⟩
  have hh : cols (A.submatrix e u) f = (cols A (u ∘ f ∘ e.symm)).submatrix e e := by
    ext; simp
  rw [num,hh,det_submatrix_equiv_self]
  exact hm _

theorem Frame.row (h : Frame g A b) {P : Matrix ι ι K} (hp : P.det ≠ 0) :
    Frame g (P*A) b := by
  obtain ⟨d,hd,hm⟩ := h
  refine ⟨d*P.det⁻¹,mul_ne_zero hd (inv_ne_zero hp),fun f => ?_⟩
  rw [num_mul,mul_assoc,inv_mul_cancel_left₀ hp]
  exact hm _

theorem Frame.cut (h : Frame g A b) {s : ι → ℝ} {p : α → ℝ} (hu : Upper A s p) :
    Frame g (Flag.cut A s p) b := by
  obtain ⟨d,hd,hm⟩ := h
  refine ⟨d,hd,fun f => ?_⟩
  rw [hu.rank]
  split
  · exact hm f
  · rw [mul_zero]
    exact g.zero _

theorem Frame.entries (h : Frame g A b) {f : ι → α} (hf : num A f ≠ 0) :
    Table g (Flag.chart A f) b := by
  obtain ⟨d,hd,hm⟩ := h
  refine ⟨d*num A f,mul_ne_zero hd hf,hm f,fun i e => ?_⟩
  rw [ratio hf,mul_assoc,mul_inv_cancel_left₀ hf]
  exact hm _

theorem Frame.normal (h : Frame g A b) {f : ι → α} (hf : cols A f = 1) :
    Table g A b := by
  have hn : num A f ≠ 0 := by rw [num,hf,det_one]; exact one_ne_zero
  simpa only [Flag.chart,hf,inv_one,Matrix.one_mul] using h.entries hn

/-- This coarse sum bound also works for any ordering of the terms. -/
theorem Gauge.sum_bound (g : Gauge K) (s : Finset α) {u : α → K}
    (h : ∀ i ∈ s, g.short b (u i)) :
    g.short (b+s.card) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact g.zero _
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,← Nat.add_assoc]
    exact g.plus (g.mono (Nat.le_add_right _ _) (h i (mem_insert_self ..)))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Gauge.sign (g : Gauge K) (j : ℕ) {x : K} (hx : g.short b x) :
    g.short b ((-1:K)^j * x) := by
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ',mul_assoc,neg_one_mul]; exact g.neg ih

private theorem finDet (g : Gauge K) {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (h : ∀ i j, g.short b (M i j)) : g.short (n * (b + g.loss + n)) M.det := by
  induction n with
  | zero => rw [det_fin_zero,zero_mul]; exact g.one
  | succ n ih =>
    rw [det_succ_row_zero]
    refine g.mono ?_ (g.sum_bound (b:=b + n*(b+g.loss+n)+g.loss) univ (fun j _ =>
      g.times (g.sign _ (h 0 j))
        (ih (M:=M.submatrix Fin.succ j.succAbove) (fun _ _ => h _ _))))
    rw [card_univ,Fintype.card_fin]
    ring_nf
    omega

/-- Laplace expansion is used in the proof only. -/
theorem Gauge.det (g : Gauge K) {M : Matrix ι ι K} (h : ∀ i j, g.short b (M i j)) :
    g.short (Fintype.card ι * (b + g.loss + Fintype.card ι)) M.det := by
  let e := (Fintype.equivFin ι).symm
  rw [← det_submatrix_equiv_self e M]
  exact finDet g (fun _ _ => h _ _)

theorem Table.frame (h : Table g A b) :
    Frame g A (Fintype.card ι * (b + g.loss + Fintype.card ι)) := by
  obtain ⟨d,hd,_,he⟩ := h
  refine ⟨d^Fintype.card ι,pow_ne_zero _ hd,fun f => ?_⟩
  rw [num,← det_smul]
  exact g.det (fun i j => he i (f j))

end WLMI.Height
end
