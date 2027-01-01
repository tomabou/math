import WLMI.Pairs.Filtration

/-!
# Projective heights for rational dictionaries

Tuples are ordered and may repeat columns. A common projective multiplier
is a witness for **all** maximal minors, never an extra computed scalar.
-/
noncomputable section

namespace WLMI.Height
open Finset Matrix Function
open WLMI.Flag

variable {ι κ α β γ : Type} [Fintype ι] [DecidableEq ι]
  {b l : ℕ} {d x y : ℚ} {A : Matrix ι α ℚ}

/-- Scaling by `d` gives an integer of absolute value at most `2^b`. -/
def Scaled (b : ℕ) (d x : ℚ) : Prop :=
  ∃ z : ℤ, |z| ≤ 2^b ∧ d*x = (z : ℚ)

/-- A projective bound for all maximal minors with a single nonzero multiplier. -/
def Bound (A : Matrix ι α ℚ) (b : ℕ) : Prop :=
  ∃ d : ℚ, d ≠ 0 ∧ ∀ f, Scaled b d (num A f)

/-- One nonzero integer denominator for a whole table. Signs need not be normalized. -/
def Entries (A : Matrix ι α ℚ) (b : ℕ) : Prop :=
  ∃ z : ℤ, z ≠ 0 ∧ |z| ≤ 2^b ∧ ∀ i e, Scaled b (z : ℚ) (A i e)

theorem Scaled.zero (b : ℕ) (d : ℚ) : Scaled b d 0 :=
  ⟨0, by simp, by simp⟩

theorem Scaled.mono (h : Scaled b d x) (hle : b ≤ l) : Scaled l d x := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz.trans (pow_le_pow_right₀ (by decide) hle),he⟩

theorem Scaled.combine (hx : Scaled b d x) (hy : Scaled b d y) {c : ℤ}
    (hc : |c| ≤ 2^l) : Scaled (b+(l+1)) d (x + (c : ℚ)*y) := by
  obtain ⟨u,hu,eu⟩ := hx
  obtain ⟨v,hv,ev⟩ := hy
  refine ⟨u+c*v,?_,?_⟩
  · have ht : (1:ℤ) ≤ 2^l := one_le_pow₀ (by decide)
    calc
      |u+c*v| ≤ |u| + |c*v| := abs_add_le _ _
      _ ≤ 2^l * 2^b + 2^l * 2^b := by
        rw [abs_mul]
        exact add_le_add (hu.trans (le_mul_of_one_le_left (by positivity) ht))
          (mul_le_mul hc hv (abs_nonneg _) (by positivity))
      _ = 2^(b+(l+1)) := by rw [pow_add, pow_succ]; ring
  · rw [Int.cast_add,Int.cast_mul,← eu,← ev]; ring

theorem Bound.mono (h : Bound A b) (hle : b ≤ l) : Bound A l := by
  obtain ⟨d,hd,hm⟩ := h
  exact ⟨d,hd,fun f => (hm f).mono hle⟩

/-- Selection, duplication and omission of columns cost no height. -/
theorem Bound.select (h : Bound A b) (e : β → α) :
    Bound (A.submatrix id e) b := by
  obtain ⟨d,hd,hm⟩ := h
  exact ⟨d,hd,fun f => hm (e ∘ f)⟩

/-- Common invertible row operations cost no projective height. -/
theorem Bound.row (h : Bound A b) {P : Matrix ι ι ℚ} (hp : P.det ≠ 0) :
    Bound (P*A) b := by
  obtain ⟨d,hd,hm⟩ := h
  refine ⟨d*P.det⁻¹,mul_ne_zero hd (inv_ne_zero hp),fun f => ?_⟩
  obtain ⟨z,hz,he⟩ := hm f
  refine ⟨z,hz,?_⟩
  rw [num_mul,mul_assoc,inv_mul_cancel_left₀ hp,he]

theorem Bound.chart (h : Bound A b) {f : ι → α} (hf : num A f ≠ 0) :
    Bound (Flag.chart A f) b := by
  apply h.row
  rw [det_nonsing_inv,Ring.inverse_eq_inv]
  exact inv_ne_zero hf

/-- Lemma 5.1 in height form. Domination is required even on a rejected trial. -/
theorem Bound.cut (h : Bound A b) {s : ι → ℝ} {p : α → ℝ} (hu : Upper A s p) :
    Bound (Flag.cut A s p) b := by
  obtain ⟨d,hd,hm⟩ := h
  refine ⟨d,hd,fun f => ?_⟩
  rw [hu.rank]
  split
  · exact hm f
  · exact Scaled.zero _ _

/-- A single denominator for every entry of one basis chart. -/
theorem Bound.entries (h : Bound A b) {f : ι → α} (hf : num A f ≠ 0) :
    Entries (Flag.chart A f) b := by
  obtain ⟨d,hd,hm⟩ := h
  obtain ⟨z,hz,he⟩ := hm f
  have hn : z ≠ 0 := by
    intro hz'
    exact mul_ne_zero hd hf (he.trans (by rw [hz',Int.cast_zero]))
  refine ⟨z,hn,hz,fun i e => ?_⟩
  obtain ⟨u,hu,he'⟩ := hm (update f i e)
  refine ⟨u,hu,?_⟩
  rw [← he,ratio hf,mul_assoc,mul_inv_cancel_left₀ hf,he']

theorem Bound.normal (h : Bound A b) {f : ι → α} (hf : cols A f = 1) :
    Entries A b := by
  have hn : num A f ≠ 0 := by rw [num,hf,det_one]; exact one_ne_zero
  simpa only [Flag.chart,hf,inv_one,Matrix.one_mul] using h.entries hn

/-- A coarse bit bound for an integer determinant, including dimension zero. -/
theorem integer_det {M : Matrix ι ι ℤ} (h : ∀ i j, |M i j| ≤ 2^b) :
    |M.det| ≤ 2^(Fintype.card ι * (b + Fintype.card ι)) := by
  let n := Fintype.card ι
  have hn : (n.factorial : ℤ) ≤ (2:ℤ)^(n*n) := by
    have hl : n.factorial ≤ 2^(n*n) := by
      rw [pow_mul]
      exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
    exact_mod_cast hl
  rw [det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, (2^b : ℤ)^n := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul,abs_unit_intCast,one_mul,Finset.abs_prod]
      have hh := prod_le_prod₀ (s:=univ) (fun i _ => abs_nonneg (M (σ i) i))
        (g:=fun _ => (2:ℤ)^b) (fun i _ => h _ _)
      simpa only [prod_const,card_univ] using hh
    _ = (n.factorial : ℤ) * (2^b)^n := by
      rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
    _ ≤ 2^(n*n) * (2^b)^n := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 2^(n*(b+n)) := by rw [Nat.mul_add,pow_add,← pow_mul,Nat.mul_comm b,mul_comm]

/-- Initialize the projective invariant once from an entrywise bound. -/
theorem Entries.bound (h : Entries A b) :
    Bound A (Fintype.card ι * (b + Fintype.card ι)) := by
  obtain ⟨d,hd,_,he⟩ := h
  refine ⟨(d:ℚ)^Fintype.card ι,pow_ne_zero _ (by exact_mod_cast hd),fun f => ?_⟩
  have hc (i j : ι) : ∃ z : ℤ, |z| ≤ 2^b ∧ (d:ℚ) * cols A f i j = z := he i (f j)
  choose z hz he' using hc
  let M : Matrix ι ι ℤ := Matrix.of z
  have hm : M.map (fun u => (u:ℚ)) = (d:ℚ) • cols A f := by
    ext i j
    exact (he' i j).symm
  refine ⟨M.det,integer_det (M:=M) hz,?_⟩
  rw [Int.cast_det,hm,det_smul]
  rfl

end WLMI.Height
end
