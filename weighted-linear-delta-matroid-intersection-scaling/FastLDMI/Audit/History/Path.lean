import FastLDMI.Audit.History.Pairs

/-! # Telescoping along the actual unroll tape -/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Unroll Arbor Harvest Numeric
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} {X : Store (Axes T I) K}
  {x y : Stripe (Axes T I) K} {L M : Mat (Axes T I) K}
  {t : Event (Axes T I) K}

def future (s : Fin k → Event (Axes T I) K) (n : ℕ) : ℕ :=
  ∑ a : Fin k, if n ≤ a.val then (s a).len.toNat else 0

omit [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K] in
theorem future_step (a : Fin k) :
    future s a.val = future s (a.val+1) + (s a).len.toNat := by
  have f (j : Fin k) :
      (if a.val ≤ j.val then (s j).len.toNat else 0) =
      (if a.val+1 ≤ j.val then (s j).len.toNat else 0) +
        (if j = a then (s a).len.toNat else 0) := by
    by_cases b : j = a
    · subst j; simp
    have n : j.val ≠ a.val := mt Fin.ext b
    simp only [if_neg b,add_zero,show a.val ≤ j.val ↔ a.val+1 ≤ j.val by omega]
  simp only [future,f,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

omit [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K] in
theorem future_end : future s k = 0 := by
  refine sum_eq_zero fun j _ => ?_
  rw [if_neg (Nat.not_le.mpr j.isLt)]

omit [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K] in
theorem future_le (n : ℕ) : future s n ≤ future s 0 := by
  refine sum_le_sum fun a _ => ?_
  rw [if_pos (Nat.zero_le _)]
  split <;> omega

variable (w : Unroll.Path (plant S) U s)

theorem cost (n : ℕ) (b : n ≤ k) :
    2 * (future s n : ℤ) + (∑ i : I, pairSum (w.x k).q i) ≤
      ∑ i : I, pairSum (w.x n).q i := by
  induction b using Nat.decreasingInduction with
  | self => simp [future_end]
  | of_succ n h ih =>
    let a : Fin k := ⟨n,h⟩
    have p := paid (w.step a) (w.valid n)
    rw [future_step a]
    dsimp only [a] at p ⊢
    omega

theorem monotone (i : I) (n : ℕ) (b : n ≤ k) :
    pairSum (w.x n).q i ≤ pairSum (w.x 0).q i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact le_trans (drop (w.step (⟨n,b⟩ : Fin k)) (w.valid n) i) (ih (by omega))

theorem shift (i : Axes T I) (n : ℕ) (b : n ≤ k) :
    |(w.x n).q i - (w.x k).q i| ≤ (future s n : ℤ) := by
  induction b using Nat.decreasingInduction with
  | self => simp [future_end]
  | of_succ n h ih =>
    let a : Fin k := ⟨n,h⟩
    have p := (w.step a).price i
    have l := (w.step a).length
    rw [future_step a]
    rw [abs_le] at ih ⊢
    dsimp only [a] at p l ⊢
    split_ifs at p <;> omega

end FastLDMI.Audit.History
