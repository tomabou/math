import GMP.Time.Total

/-!
# Returning to the original graph

The reduction may discard every pair. Its budget also includes the
greedy first pass. For nonempty reduced inputs the vertex and pair
counts decrease, n ≤ 4m, and duplicate removal gives m ≤ n⁴.
-/

namespace GMP.Time

noncomputable section

open Asymptotics

/-- The target expressed in original input parameters, with natural
logarithm. The empty graph is handled separately. -/
def target (n m : ℕ) : ℝ :=
  (n : ℝ) + (m : ℝ) * Real.sqrt n * Real.log (2 * (n : ℝ))

/-- A cost account for a run on an original instance. The startup
allowance includes the greedy length-one pass. The work remaining
after that pass must be charged to the actual table contracts, or
be zero if no reduced computation is needed. -/
structure Account (n m c : ℕ) (C : ℝ) where
  setup : ℕ
  work : ℕ
  setup_bound : (setup : ℝ) ≤ C * ((n : ℝ) + m * W n)
  reduction : work = 0 ∨
    ∃ n' m' : ℕ, 0 < n' ∧ n' ≤ n ∧ m' ≤ m ∧ n' ≤ 4*m' ∧ m' ≤ n'^4 ∧
      ∃ (t : Trace n') (p : Contracts t m' c C), work ≤ p.measured

variable {n m c : ℕ} {C : ℝ}

/-- The same account bounds preprocessing and all its reduced phases. -/
def Account.elapsed (r : Account n m c C) := r.setup + r.work

theorem core_mono {n' m' : ℕ} (hn : n' ≤ n) (hm : m' ≤ m) :
    core n' m' ≤ core n m := by
  unfold core
  exact mul_le_mul (mul_le_mul (Nat.cast_le.mpr hm) (W_mono hn) (W_nonneg n')
    (Nat.cast_nonneg _)) (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn)) (Real.sqrt_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (W_nonneg n))

theorem target_ge_vertices (hn : 0 < n) (m : ℕ) : (n : ℝ) ≤ target n m := by
  have hl : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ 2*n by omega))
  unfold target
  exact le_add_of_nonneg_right (by positivity)

theorem target_nonneg (hn : 0 < n) (m : ℕ) : 0 ≤ target n m :=
  (Nat.cast_nonneg _).trans (target_ge_vertices hn m)

theorem core_le_target (hn : 0 < n) (m : ℕ) :
    core n m ≤ (2 / Real.log 2) * target n m := by
  have h := W_le_log hn
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold core target
  calc
    _ ≤ (m:ℝ) * ((2 / Real.log 2) * Real.log (2 * (n:ℝ))) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
        (Real.sqrt_nonneg _)
    _ = (2 / Real.log 2) * ((m:ℝ) * Real.sqrt n * Real.log (2 * (n:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by positivity)

theorem setup_le_target (hn : 0 < n) (m : ℕ) :
    (n:ℝ) + m * W n ≤ (1 + 2 / Real.log 2) * target n m := by
  have h : (m:ℝ) * W n ≤ core n m :=
    le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (W_nonneg n)) (sqrt_one hn)
  linarith only [h.trans (core_le_target hn m), target_ge_vertices hn m]

/-- Conditional U3 summation theorem. All constants are uniform in
the original input, its reduction, and the table histories. The
numerical theorem does not assume a bound on the total number of
tables or on the sum of logarithmic factors across bands. -/
theorem u3 (c : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n m : ℕ} {C : ℝ} (r : Account n m c C),
      0 ≤ C → 0 < n → (r.elapsed : ℝ) ≤ D * C * target n m := by
  obtain ⟨E,hE,he⟩ := reduced_bound c
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + 2 / Real.log 2 + E * (2 / Real.log 2), by positivity, ?_⟩
  intro n m C r hC hn
  have hs := r.setup_bound.trans (mul_le_mul_of_nonneg_left (setup_le_target hn m) hC)
  have hw : (r.work : ℝ) ≤ E * C * core n m := by
    rcases r.reduction with hzero | ⟨n',m',hn',hnn,hmm,hm',_,t,p,hp⟩
    · rw [hzero, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg hE hC) (core_nonneg n m)
    · exact (Nat.cast_le.mpr hp).trans ((he p hC hn' hm').trans
        (mul_le_mul_of_nonneg_left (core_mono hnn hmm) (mul_nonneg hE hC)))
  have hw' := hw.trans (mul_le_mul_of_nonneg_left (core_le_target hn m) (mul_nonneg hE hC))
  unfold Account.elapsed
  rw [Nat.cast_add]
  linarith only [hs,hw']

/-- Big-O form for any family of nonempty input instances. No relation
between the growth rates of m and n is imposed. -/
theorem u3_isBigO {ι : Type*} (l : Filter ι) {N M : ι → ℕ}
    (hN : ∀ i, 0 < N i) (hC : 0 ≤ C) (r : ∀ i, Account (N i) (M i) c C) :
    (fun i => ((r i).elapsed : ℝ)) =O[l] (fun i => target (N i) (M i)) := by
  obtain ⟨D,_,h⟩ := u3 c
  apply IsBigO.of_bound (D * C)
  exact Filter.Eventually.of_forall (fun i => by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (target_nonneg (hN i) _)]
    exact h (r i) hC (hN i))

end

end GMP.Time
