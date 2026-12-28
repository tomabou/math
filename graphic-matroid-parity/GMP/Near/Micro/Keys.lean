import GMP.Near.Micro.Mark

/-!
# Selecting the branching positions of a sorted sequence

Every change of a prefix already occurs between two consecutive
keys of that prefix's parent interval. Repeated keys cost only
one comparison each and are retained with multiplicity.
-/

namespace GMP.Near.Micro

structure Keys (n a : ℕ) (v : ℕ → ℕ) : Prop where
  fit : ∀ i < a, v i < 2^n
  sorted : ∀ i j, i ≤ j → j < a → v i ≤ v j

structure Index (n a m : ℕ) (v : ℕ → ℕ) : Prop extends Keys n a v where
  small : m < 2^n
  range : radix n m ≤ 2^a
  selected : ∀ i j, i < a → j < a → ∀ d, Split (v i) (v j) d → digit m d = 1

def action (n : ℕ) (v : ℕ → ℕ) (i m : ℕ) := mark m (peak n (v (i-1)) (v i))

def mask (n a : ℕ) (v : ℕ → ℕ) := sweep (action n v) 0 a

variable {n a m d i j : ℕ} {v : ℕ → ℕ}

theorem Keys.adjacent (h : Keys n a v)
    (marked : ∀ i < a, Split (v (i-1)) (v i) d → digit m d = 1)
    (le : i ≤ j) (hj : j < a) (s : Split (v i) (v j) d) : digit m d = 1 := by
  induction j with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero le
    exact (s.2 (by rw [eq])).elim
  | succ j ih =>
    have low : i ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne le (fun e => s.2 (by rw [e])))
    have mid : high (v i) (d+1) = high (v j) (d+1) :=
      le_antisymm (high_mono _ (h.sorted i j low (by omega)))
        ((high_mono _ (h.sorted j (j+1) (Nat.le_succ _) hj)).trans_eq s.1.symm)
    by_cases eq : high (v i) d = high (v j) d
    · apply marked (j+1) hj
      exact ⟨mid.symm.trans s.1,fun same => s.2 (eq.trans same)⟩
    exact ih low (by omega) ⟨mid,eq⟩

structure Recorded (n : ℕ) (v : ℕ → ℕ) (a m : ℕ) : Prop where
  small : m < 2^n
  range : radix n m ≤ 2^a
  marked : ∀ i < a, ∀ d, Split (v (i-1)) (v i) d → digit m d = 1

theorem Recorded.add (h : Recorded n v i m)
    (left : v (i-1) < 2^n) (right : v i < 2^n) :
    Recorded n v (i+1) (action n v i m) := by
  unfold action
  by_cases eq : v (i-1) = v i
  · rw [eq,peak_self,mark_zero]
    refine ⟨h.small,h.range.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),?_⟩
    intro j hj d s
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with same|lt
    · subst j
      exact (s.2 (congrArg (high · d) eq)).elim
    exact h.marked j lt d s
  obtain ⟨d,lt,sp⟩ := Split.exists left right eq
  rw [sp.peak lt]
  refine ⟨mark_lt lt h.small,(radix_mark n m d).trans ?_,?_⟩
  · rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ h.range
  intro j hj t s
  rw [digit_mark]
  split
  · rfl
  next ne =>
    have u : j ≠ i := fun e => ne ((e ▸ s : Split (v (i-1)) (v i) t).unique sp)
    exact h.marked j (by omega) t s

theorem Keys.index (h : Keys n a v) : Index n a (mask n a v) v := by
  have data : Recorded n v a (mask n a v) := by
    refine sweep_spec (Recorded n v) ⟨two_pos n,by simp [radix_zero],by simp⟩ ?_
    intro i hi _ r
    exact r.add (h.fit _ (by omega)) (h.fit _ hi)
  refine ⟨h,data.small,data.range,?_⟩
  intro i j hi hj d s
  rcases le_total i j with le|ge
  · exact h.adjacent (fun k hk => data.marked k hk d) le hj s
  exact h.adjacent (fun k hk => data.marked k hk d) ge hi s.symm

end GMP.Near.Micro
