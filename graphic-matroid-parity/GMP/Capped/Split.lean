import GMP.Capped.Count
import GMP.Time.Total

/-!
# Splitting the measured bill, preserving every charge

The restricted trace retains the very same gaps, replaces the J3
entry lists by empty lists and keeps every other table. Its spent
inequality is inherited by monotonicity. The disjoint J3 part
uses the actual schedule and the cap proved in Capped.Count.
-/

namespace GMP.Capped

open GMP.Time Finset

variable {n m c i : ℕ} {C : ℝ} {t : Trace n}

def away (t : Trace n) : Trace n where
  tables i := if third n i then [] else t.tables i
  gap := t.gap
  distance := t.distance
  spent i hi := by
    refine le_trans ?_ (t.spent i hi)
    apply Nat.add_le_add_right
    split
    · exact Nat.zero_le _
    exact le_rfl

def other (n : ℕ) (steps : ℕ → ℕ) (i : ℕ) :=
  if third n i then 0 else steps i

def active (n : ℕ) := (Icc 1 n).filter (third n)

theorem split_sum (n : ℕ) (steps : ℕ → ℕ) :
    (∑ i ∈ Icc 1 n, other n steps i) + (∑ i ∈ active n, steps i) =
      ∑ i ∈ Icc 1 n, steps i := by
  rw [active,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold other
  split <;> simp

structure Prices (t : Trace n) (m c : ℕ) (C : ℝ) where
  outside : Contracts (away t) m c C
  steps : ℕ → ℕ
  inside : ∀ i ∈ active n,
    Restart.Schedule 1 (j3Cap n i) (t.tables i) ∧
      (steps i : ℝ) ≤ C * (t.tables i).length * jUnit n m c i (2/5) (5/2)

namespace Prices

variable (p : Prices t m c C)

def measured := p.outside.measured + ∑ i ∈ active n, p.steps i

theorem cost_j3 (hC : 0 ≤ C) (hn : 0 < n) (hm : n ≤ 4*m) :
    ((∑ i ∈ active n, p.steps i : ℕ) : ℝ) ≤ 112 * C * shortScale n m c := by
  have hp (i) (hi : i ∈ active n) : 0 < i := (mem_Icc.mp (mem_filter.mp hi).1).1
  have hx (i) (hi : i ∈ active n) := (third_iff hn).mp (mem_filter.mp hi).2
  have count := count_j3 t hn hp (fun i hi => (hx i hi).1.le) (fun i hi => (hx i hi).2)
    (fun i hi => (p.inside i hi).1)
  let u := 14 * ((m:ℝ) * scale n (1/4096) * W n ^ (c+1))
  have hw := W_nonneg n
  have hz := scale_nonneg n (1/4096)
  have pos : 0 ≤ u := by unfold u; positivity
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ active n, C * u * (t.tables i).length := by
      apply sum_le_sum
      intro i hi
      have lo := (hx i hi).2.trans (scale_mono hn (show cutoff ≤ 1/2 by norm_num [cutoff]))
      rw [mul_right_comm]
      exact (p.inside i hi).2.trans (mul_le_mul_of_nonneg_left
        (jUnit_le c hn hm (hp i hi) (lo.trans_eq (scale_sqrt _)) (by norm_num) (by norm_num))
        (by positivity))
    _ = C * u * ∑ i ∈ active n, ((t.tables i).length : ℝ) := (mul_sum _ _ _).symm
    _ ≤ C * u * (8 * scale n cutoff * W n) :=
      mul_le_mul_of_nonneg_left count (by positivity)
    _ = _ := by unfold u shortScale; ring

end Prices

theorem price_bound (c : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n m : ℕ} {C : ℝ} {t : Trace n} (p : Prices t m c C),
      0 ≤ C → 0 < n → n ≤ 4*m → (p.measured : ℝ) ≤ D * C * core n m := by
  obtain ⟨D,hD,total⟩ := Time.reduced_bound c
  obtain ⟨B,hB,b⟩ := shortScale_le c
  refine ⟨D+112*B,by positivity,?_⟩
  intro n m C t p hC hn hm
  have rest := total p.outside hC hn hm
  have middle := (p.cost_j3 hC hn hm).trans
    (mul_le_mul_of_nonneg_left (b (m := m) hn) (by positivity))
  rw [Prices.measured,Nat.cast_add]
  exact (add_le_add rest middle).trans_eq (by ring)

end GMP.Capped
