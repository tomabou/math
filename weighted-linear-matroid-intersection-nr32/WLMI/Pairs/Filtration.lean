import WLMI.Spec

/-!
# Taking the part of a represented matroid on which a price is maximal

Only real addition and comparison are used for this statement. All column
families are ordered, and repeated columns are permitted in the minor tests.
-/
noncomputable section

set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix
variable {K ι α : Type} [Field K] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι α K} {f g : ι → α} {x : ι → ℝ} {p q : α → ℝ}

def cols (A : Matrix ι α K) (f : ι → α) : Matrix ι ι K := A.submatrix id f
def num (A : Matrix ι α K) (f : ι → α) := (cols A f).det
def chart (A : Matrix ι α K) (f : ι → α) := (cols A f)⁻¹ * A
def gain (p : α → ℝ) (f : ι → α) := ∑ i, p (f i)
def Upper (A : Matrix ι α K) (x : ι → ℝ) (p : α → ℝ) :=
  ∀ i e, A i e ≠ 0 → p e ≤ x i
def cut (A : Matrix ι α K) (x : ι → ℝ) (p : α → ℝ) :=
  Matrix.of fun i e => if p e = x i then A i e else 0

@[simp] theorem cols_apply (A : Matrix ι α K) (f : ι → α) (i j : ι) :
    cols A f i j = A i (f j) := rfl
@[simp] theorem cut_apply (A : Matrix ι α K) (x : ι → ℝ) (p : α → ℝ) (i : ι) (e : α) :
    cut A x p i e = if p e = x i then A i e else 0 := rfl

theorem cols_mul (B : Matrix ι ι K) (A : Matrix ι α K) (f : ι → α) :
    cols (B * A) f = B * cols A f := by ext; simp [Matrix.mul_apply]

theorem num_mul (B : Matrix ι ι K) (A : Matrix ι α K) (f : ι → α) :
    num (B * A) f = B.det * num A f := by rw [num,cols_mul,det_mul]; rfl

theorem num_chart (A : Matrix ι α K) (f g : ι → α) :
    num (chart A f) g = (num A f)⁻¹ * num A g := by
  rw [chart,num_mul,det_nonsing_inv,Ring.inverse_eq_inv]; rfl

theorem chart_cols (hf : num A f ≠ 0) : cols (chart A f) f = 1 := by
  rw [chart,cols_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hf)]

theorem num_change (A : Matrix ι α K) (f : ι → α) (i : ι) (e : α) :
    num A (update f i e) = ((cols A f).cramer (A.col e)) i := by
  rw [Matrix.cramer_apply,num]
  congr 1
  ext j k
  rw [Matrix.updateCol_apply,cols_apply,cols_apply,Function.update_apply]
  split <;> rfl

theorem ratio (hf : num A f ≠ 0) (i : ι) (e : α) :
    chart A f i e = (num A f)⁻¹ * num A (update f i e) := by
  rw [← num_chart,num_change,chart_cols hf,Matrix.cramer_eq_adjugate_mulVec]
  simp

theorem exchange (hf : num A f ≠ 0) (i : ι) (e : α) :
    chart A f i e ≠ 0 ↔ num A (update f i e) ≠ 0 := by
  rw [ratio hf]
  exact ⟨right_ne_zero_of_mul,mul_ne_zero (inv_ne_zero hf)⟩

theorem matching (hf : num A f ≠ 0) :
    ∃ σ : Equiv.Perm ι, ∀ i, A (σ i) (f i) ≠ 0 := by
  by_contra! h
  apply hf
  rw [num,det_apply']
  apply sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ := h σ
  rw [prod_eq_zero (f := fun j => cols A f (σ j) j) (mem_univ i) (show cols A f (σ i) i = 0 from hi),mul_zero]

theorem Upper.cap (h : Upper A x p) (hf : num A f ≠ 0) : gain p f ≤ ∑ i, x i := by
  obtain ⟨σ,hσ⟩ := matching hf
  rw [← Equiv.sum_comp σ x]
  exact sum_le_sum (fun i _ => h _ _ (hσ i))

theorem Upper.rank (h : Upper A x p) (f : ι → α) :
    num (cut A x p) f = if gain p f = ∑ i, x i then num A f else 0 := by
  by_cases he : gain p f = ∑ i, x i
  · rw [ite_eq_left he,num,num,det_apply',det_apply']
    refine sum_congr rfl fun σ _ => ?_
    by_cases h₁ : ∀ i, A (σ i) (f i) ≠ 0
    · have hh := (sum_eq_sum_iff_of_le
        (s := univ) (f := fun i => p (f i)) (g := fun i => x (σ i))
        (fun i _ => h _ _ (h₁ i))).mp (he.trans (Equiv.sum_comp σ x).symm)
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [cols_apply,cols_apply,cut_apply,ite_eq_left (hh i hi)]
    · push Not at h₁
      obtain ⟨i,hi⟩ := h₁
      have hc : cols (cut A x p) f (σ i) i = 0 := by simp [hi]
      rw [prod_eq_zero (f := fun j => cols (cut A x p) f (σ j) j) (mem_univ i) hc,prod_eq_zero (f := fun j => cols A f (σ j) j) (mem_univ i)
        (show cols A f (σ i) i = 0 from hi)]
  · rw [ite_eq_right he]
    by_contra hz
    apply he
    obtain ⟨σ,hσ⟩ := matching hz
    rw [← Equiv.sum_comp σ x]
    apply sum_congr rfl
    intro i _
    exact of_not_not fun hn => hσ i (by rw [cut_apply,ite_eq_right hn])

theorem Upper.kept (h : Upper A x p) :
    num (cut A x p) f ≠ 0 ↔ num A f ≠ 0 ∧ gain p f = ∑ i, x i := by
  rw [h.rank]; split <;> simp_all

theorem gain_change (p : α → ℝ) (f : ι → α) (i : ι) (e : α) :
    gain p (update f i e) = gain p f + p e - p (f i) := by
  have he : (fun j => p (update f i e j)) = update (fun j => p (f j)) i (p e) := by
    funext j
    simp only [Function.update_apply]
    split <;> rfl
  unfold gain
  have hh := sum_update_of_mem (mem_univ i) (fun j => p (f j)) (p (f i))
  simp only [update_eq_self] at hh
  rw [he,sum_update_of_mem (mem_univ i),hh]
  ring

end WLMI.Flag
end

/-!
# Filtrations on full minor tests

The ideal computation uses a predicate on pure ordered tuples of columns.
This decouples the recursive choices from the field used to evaluate a
projection. A filtration is recorded by one ordered list of classes.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix
variable {K ι α : Type} [Field K] [Fintype ι] [DecidableEq ι]
  {A B : Matrix ι α K} {f g : ι → α} {x : ι → ℝ} {p q u : α → ℝ}

abbrev Law (ι α : Type) := (ι → α) → Prop
def law (A : Matrix ι α K) : Law ι α := fun f => num A f ≠ 0
variable {P Q R : Law ι α}

def Dom (P : Law ι α) (f : ι → α) (p : α → ℝ) :=
  ∀ i e, P (update f i e) → p e ≤ p (f i)

def Exchange (P : Law ι α) := ∀ ⦃f g⦄, P f → P g →
  ∃ σ : Equiv.Perm ι, ∀ i, P (update f (σ i) (g i))

theorem represented (A : Matrix ι α K) : Exchange (law A) := by
  intro f g hf hg
  have h : num (chart A f) g ≠ 0 := by rw [num_chart]; exact mul_ne_zero (inv_ne_zero hf) hg
  obtain ⟨σ,hσ⟩ := matching h
  exact ⟨σ,fun i => (exchange hf _ _).mp (hσ i)⟩

structure Filter (P Q : Law ι α) (p : α → ℝ) : Prop where
  old : ∀ ⦃g⦄, Q g → P g
  max : ∀ ⦃f g⦄, Q f → P g → gain p g ≤ gain p f
  all : ∀ ⦃f g⦄, Q f → P g → gain p g = gain p f → Q g

theorem neutral (P : Law ι α) : Filter P P (fun _ => 0) :=
  ⟨fun _ h => h,fun _ _ _ _ => by simp [gain],fun _ _ _ h _ => h⟩

theorem Filter.iff (h : Filter P Q p) (hf : Q f) :
    Q g ↔ P g ∧ gain p g = gain p f :=
  ⟨fun hg => ⟨h.old hg,le_antisymm (h.max hf (h.old hg)) (h.max hg (h.old hf))⟩,
    fun hg => h.all hf hg.1 hg.2⟩

theorem Filter.dom (h : Filter P Q p) (hf : Q f) : Dom P f p := by
  intro i e he
  have := h.max hf he
  rw [gain_change] at this
  linarith

theorem Filter.local_iff (h : Filter P Q p) (hf : Q f) (i : ι) (e : α) :
    Q (update f i e) ↔ P (update f i e) ∧ p e = p (f i) := by
  rw [h.iff hf,gain_change,add_sub_right_comm]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,by linarith⟩

theorem Filter.exchange (h : Filter P Q p) (hP : Exchange P) : Exchange Q := by
  intro f g hf hg
  obtain ⟨σ,hσ⟩ := hP (h.old hf) (h.old hg)
  have h₁ : gain p g = ∑ i, p (f (σ i)) :=
    ((h.iff hf).mp hg).2.trans (Equiv.sum_comp σ (p ∘ f)).symm
  have h₂ := (sum_eq_sum_iff_of_le (s:=univ) (f:=p ∘ g) (g:=fun i => p (f (σ i)))
    (fun i _ => h.dom hf _ _ (hσ i))).mp h₁
  exact ⟨σ,fun i => (h.local_iff hf _ _).mpr ⟨hσ i,h₂ i (mem_univ _)⟩⟩

theorem Upper.filter (h : Upper A x p) : Filter (law A) (law (cut A x p)) p where
  old _ hg := (h.kept.mp hg).1
  max _ _ hf hg := (h.cap hg).trans_eq (h.kept.mp hf).2.symm
  all _ _ hf hg he := h.kept.mpr ⟨hg,he.trans (h.kept.mp hf).2⟩

structure Combine (p q u : α → ℝ) : Prop where
  order : ∀ i j, u i ≤ u j ↔ p i < p j ∨ p i = p j ∧ q i ≤ q j

theorem Combine.same (h : Combine p q u) {i j : α} : u i = u j ↔ p i = p j ∧ q i = q j := by
  rw [le_antisymm_iff,h.order,h.order]
  constructor
  · rintro ⟨h₁|⟨h₁,h₂⟩,h₃|⟨h₃,h₄⟩⟩ <;> first | exact ⟨h₁, le_antisymm h₂ h₄⟩ | exfalso; linarith
  · rintro ⟨hp,hq⟩
    exact ⟨.inr ⟨hp,hq.le⟩,.inr ⟨hp.symm,hq.ge⟩⟩

theorem Filter.trans (h : Filter P Q p) (k : Filter Q R q) (hc : Combine p q u)
    (hP : Exchange P) : Filter P R u := by
  have hh (f) (hf : R f) (i e) (he : P (update f i e)) :
      u e ≤ u (f i) ∧ (u e = u (f i) ↔ R (update f i e)) := by
    rw [hc.order,hc.same,k.local_iff hf,h.local_iff (k.old hf)]
    obtain h₁|h₁ := lt_or_eq_of_le (h.dom (k.old hf) i e he)
    · exact ⟨.inl h₁,by simp [h₁.ne]⟩
    · refine ⟨.inr ⟨h₁,k.dom hf i e ((h.local_iff (k.old hf) i e).mpr ⟨he,h₁⟩)⟩,by simp [h₁,he]⟩
  refine ⟨fun _ hr => h.old (k.old hr),?_,?_⟩
  · intro f g hf hg
    obtain ⟨σ,hσ⟩ := hP (h.old (k.old hf)) hg
    unfold gain
    rw [← Equiv.sum_comp σ (fun i => u (f i))]
    exact sum_le_sum fun i _ => (hh f hf _ _ (hσ i)).1
  · intro f g hf hg he
    obtain ⟨σ,hσ⟩ := hP (h.old (k.old hf)) hg
    have hu := (sum_eq_sum_iff_of_le (s:=univ) (f:=u ∘ g) (g:=fun i => u (f (σ i)))
      (fun i _ => (hh f hf _ _ (hσ i)).1)).mp (he.trans (Equiv.sum_comp σ (u ∘ f)).symm)
    have hpq i : p (g i) = p (f (σ i)) ∧ q (g i) = q (f (σ i)) :=
      hc.same.mp (hu i (mem_univ _))
    have hq : gain q g = gain q f := (sum_congr rfl (fun i _ => (hpq i).2)).trans
      (Equiv.sum_comp σ (q ∘ f))
    have hp : gain p g = gain p f := (sum_congr rfl (fun i _ => (hpq i).1)).trans
      (Equiv.sum_comp σ (p ∘ f))
    exact k.all hf (h.all (k.old hf) hg hp) hq

end WLMI.Flag
end
