import GMP.Time.Near

/-!
# Local cost contracts and their uniform majorants

The quantities below are the right hand sides of the implementation
lemmas. The same absolute coefficient can accommodate a construction
and a final verification search. Nothing here treats those
implementation lemmas as proved by the numerical analysis.
-/

namespace GMP.Time

noncomputable section

/-- U1, with a bound on the number of rounds. -/
def search (n m r : ℕ) : ℝ := m * W n + (1+r) * scale n (1/4)

/-- H1 with an explicit, fixed logarithm exponent and the search charge. -/
def hUnit (n m c ℓ : ℕ) : ℝ := search n m ℓ + (m : ℝ) * ℓ * scale n (1/64) * W n ^ c

/-- J2 or J3 according to the reciprocal exponents p and q. -/
def jUnit (n m c ℓ : ℕ) (p q : ℝ) : ℝ :=
  search n m ℓ + (m * scale n (1/4096) + scale n (1/64) * ℓ * (cap n ℓ p : ℝ)^q) * W n ^ c

/-- The Q1' charge, after synchronous search, in the unpacked case. -/
def qSlow (n m c ℓ : ℕ) : ℝ :=
  m * W n * (levels n ℓ : ℝ)^c +
    ((ℓ : ℝ) * (size n ℓ : ℝ)^140 + scale n (4/5)) * W n ^ c

/-- The fourth range uses Q6 or Q1' according to an integer comparison. -/
def qUnit (n m c ℓ : ℕ) : ℝ :=
  search n m ℓ + if size n ℓ ^ 10000 ≤ width n then m * W n else qSlow n m c ℓ

/-- Final target in the reduced variables. -/
def core (n m : ℕ) : ℝ := (m : ℝ) * W n * Real.sqrt n

variable {n m ℓ c : ℕ} {p q : ℝ}

theorem core_nonneg (n m : ℕ) : 0 ≤ core n m := by
  have := W_nonneg n
  unfold core
  positivity

theorem sqrt_one (hn : 0 < n) : 1 ≤ Real.sqrt n := by
  rw [← scale_sqrt]
  exact scale_ge_one hn (by norm_num)

theorem quarter_le_sqrt (hn : 0 < n) : scale n (1/4) ≤ Real.sqrt n := by
  rw [← scale_sqrt]
  exact scale_mono hn (by norm_num)

theorem sqrt_le_vertices (hn : 0 < n) : Real.sqrt n ≤ n := by
  rw [← scale_sqrt]
  exact scale_le_self hn (by norm_num)

theorem vertices_le_edges (hm : n ≤ 4*m) : (n : ℝ) ≤ 4*m := by exact_mod_cast hm

theorem search_short (hn : 0 < n) (hm : n ≤ 4*m)
    (hx : (ℓ : ℝ) ≤ Real.sqrt n) :
    search n m ℓ ≤ 9 * ((m : ℝ) * W n) := by
  have hw := W_one hn
  have h := scale_nonneg n (1/4)
  have hl : 1+(ℓ:ℝ) ≤ 2*Real.sqrt n := by linarith only [sqrt_one hn, hx]
  have hmn := vertices_le_edges hm
  have hmW : (m : ℝ) ≤ m * W n := le_mul_of_one_le_right (Nat.cast_nonneg _) hw
  unfold search
  have h1 := mul_le_mul hl (quarter_le_sqrt hn) h (by positivity)
  rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
  linarith

theorem hUnit_le (c : ℕ) (hn : 0 < n) (hm : n ≤ 4*m) (hℓ : 0 < ℓ)
    (hx : (ℓ : ℝ) ≤ Real.sqrt n) :
    hUnit n m c ℓ ≤ 10 * ((m : ℝ) * W n ^ (c+1)) * (ℓ * scale n (1/64)) := by
  have hw := W_one hn
  have hw0 := W_nonneg n
  have hw1 : W n ≤ W n ^ (c+1) := le_self_pow₀ hw (by omega)
  have hw2 : W n ^ c ≤ W n ^ (c+1) := pow_le_pow_right₀ hw (Nat.le_succ _)
  have hli : 1 ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ from hℓ)
  have hs := search_short hn hm hx
  have hz := scale_ge_one hn (by norm_num : (0:ℝ) ≤ 1/64)
  have h1 : (m : ℝ) * W n ≤ (m : ℝ) * W n ^ (c+1) * (ℓ * scale n (1/64)) :=
    (mul_le_mul_of_nonneg_left hw1 (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hli hz))
  have h2 := mul_le_mul_of_nonneg_left hw2 (by positivity : (0:ℝ) ≤ m * (ℓ:ℝ) * scale n (1/64))
  unfold hUnit
  linarith only [h1,h2,hs]

theorem jUnit_le (c : ℕ) (hn : 0 < n) (hm : n ≤ 4*m) (hℓ : 0 < ℓ)
    (hx : (ℓ : ℝ) ≤ Real.sqrt n) (hq : 0 ≤ q) (hpq : p*q = 1) :
    jUnit n m c ℓ p q ≤ 14 * ((m : ℝ) * scale n (1/4096) * W n ^ (c+1)) := by
  have hw := W_one hn
  have hw0 := W_nonneg n
  have hw1 : W n ≤ W n ^ (c+1) := le_self_pow₀ hw (by omega)
  have hw2 : W n ^ c ≤ W n ^ (c+1) := pow_le_pow_right₀ hw (Nat.le_succ _)
  have hz := scale_ge_one hn (by norm_num : (0:ℝ) ≤ 1/4096)
  have hmz := le_mul_of_one_le_right (Nat.cast_nonneg m : (0:ℝ) ≤ m) hz
  have h1 := mul_le_mul hmz hw1 hw0 (by positivity)
  have hb := (cap_budget hn hℓ hq hpq).trans (vertices_le_edges hm)
  have hu : (m:ℝ) * scale n (1/4096) + scale n (1/64) * ℓ * (cap n ℓ p : ℝ) ^ q ≤
      5*m*scale n (1/4096) := by linarith only [hmz,hb]
  have h2 := mul_le_mul hu hw2 (by positivity) (by positivity)
  unfold jUnit
  linarith only [search_short hn hm hx, h1, h2]

/-- The lower order part of Q1' has a uniform O(m) bound. -/
theorem qError_le (c : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {n m ℓ : ℕ}, 0 < n → n ≤ 4*m →
      scale n cutoff ≤ (ℓ : ℝ) → (ℓ : ℝ) ≤ Real.sqrt n →
      ((ℓ : ℝ) * (size n ℓ : ℝ)^140 + scale n (4/5)) * W n ^ c ≤ E * m := by
  obtain ⟨D, hD, h⟩ := absorb c (by norm_num : (0:ℝ) < 1/5)
  refine ⟨(3^140+1) * D * 4, by positivity, ?_⟩
  intro n m ℓ hn hm hA hX
  have hw := W_nonneg n
  have hs := scale_nonneg n (4/5)
  calc
    _ ≤ ((3^140 + 1) * scale n (4/5)) * (D * scale n (1/5)) :=
      mul_le_mul (small_overhead hn hA hX) (h n hn) (by positivity) (by positivity)
    _ = (3^140 + 1) * D * (scale n (4/5) * scale n (1/5)) := by ring
    _ = (3^140 + 1) * D * n := by
      rw [scale_mul hn, show (4:ℝ)/5 + 1/5 = 1 by norm_num, scale_one]
    _ ≤ (3^140 + 1) * D * (4*m) :=
      mul_le_mul_of_nonneg_left (vertices_le_edges hm) (by positivity)
    _ = _ := by ring

/-- The cost per near-critical table is at most a fixed polynomial in
its band index times m times the bit width. -/
theorem qUnit_le (c : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {n m ℓ : ℕ}, 0 < n → n ≤ 4*m →
      scale n cutoff ≤ (ℓ : ℝ) → (ℓ : ℝ) ≤ Real.sqrt n →
      qUnit n m c ℓ ≤ Q * ((m:ℝ) * W n) * ((band n ℓ : ℝ)+1)^c := by
  obtain ⟨E, hE, he⟩ := qError_le c
  refine ⟨10 + 30004^c + E, by positivity, ?_⟩
  intro n m ℓ hn hm hA hX
  let z := ((band n ℓ : ℝ)+1)^c
  have hz : 1 ≤ z := one_le_pow₀ (by simp)
  have hw := W_one hn
  have hmw : (m : ℝ) ≤ m * W n := le_mul_of_one_le_right (Nat.cast_nonneg _) hw
  have hmw0 : 0 ≤ (m : ℝ) * W n := (Nat.cast_nonneg _).trans hmw
  have hz' : (m : ℝ) * W n ≤ m * W n * z := le_mul_of_one_le_right hmw0 hz
  have hz0 := hmw0.trans hz'
  have hh := mul_nonneg hE hz0
  have hg := mul_nonneg (by positivity : (0:ℝ) ≤ 30004^c) hz0
  have hs := search_short hn hm hX
  change qUnit n m c ℓ ≤ (10 + 30004^c + E) * ((m:ℝ) * W n) * z
  unfold qUnit
  split
  · linarith only [hz',hz0,hh,hg,hs]
  · next hnot =>
    have hlevel : (levels n ℓ : ℝ) ≤ 30004 * ((band n ℓ : ℝ)+1) := by
      exact_mod_cast levels_le (n := n) (ℓ := ℓ) rfl hnot
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hlevel c
    rw [mul_pow] at hp
    change _ ≤ 30004^c * z at hp
    have hd := mul_le_mul_of_nonneg_left hp hmw0
    have herror := (he hn hm hA hX).trans
      (mul_le_mul_of_nonneg_left (hmw.trans hz') hE)
    unfold qSlow
    linarith only [hz',hz0,hs,hd,herror]

end

end GMP.Time
