import NR53.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
A dyadic harmonic potential for the expensive root visits in one digit.
All weights below are for the proof only. In particular no square root is
an instruction of the algorithm.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Cost
open NR53 Finset Real

def harm (m : ℕ) : ℝ := ∑ i ∈ range m, 1 / ((i:ℝ)+1)

theorem harm_nonneg (m : ℕ) : 0 ≤ harm m := by
  unfold harm
  exact sum_nonneg fun _ _ => by positivity

theorem harm_mono {m n : ℕ} (h : m ≤ n) : harm m ≤ harm n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => by positivity

theorem harm_drop {s t : ℕ} (le : s ≤ t) :
    ((t-s:ℕ):ℝ) / (t:ℝ) ≤ harm t - harm s := by
  have add : s + (t-s) = t := by omega
  have E : harm t - harm s =
      ∑ i ∈ range (t-s), 1 / ((↑(s+i):ℝ)+1) := by
    unfold harm
    conv => lhs; lhs; rw [← add, sum_range_add]
    ring
  rw [E]
  calc
    _ = ∑ _i ∈ range (t-s), 1 / (t:ℝ) := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have q : s+i+1 ≤ t := by have := mem_range.mp hi; omega
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast q)

theorem harm_double {m : ℕ} (pos : 0 < m) : harm (m + m) ≤ harm m + 1 := by
  unfold harm
  rw [sum_range_add]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _i ∈ range m, 1 / (m:ℝ) := by
      apply sum_le_sum
      intro i _
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (show m ≤ m+i+1 by omega))
    _ = 1 := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self (by positivity)]

theorem harm_two (k : ℕ) : harm (2^k) ≤ (k:ℝ)+1 := by
  induction k with
  | zero => simp [harm]
  | succ k ih =>
    rw [pow_succ, mul_two]
    calc
      _ ≤ _ := harm_double (by positivity)
      _ ≤ _ := by push_cast; linarith

theorem harm_log (m : ℕ) : harm m ≤ 3*(logFactor m:ℝ) := by
  have h : m ≤ 2^(logFactor m + 1) := by
    have e : m+2 < 2^(logFactor m + 1) := Nat.lt_pow_succ_log_self (by decide) _
    omega
  refine (harm_mono h).trans ((harm_two _).trans ?_)
  have : (1:ℝ) ≤ logFactor m := by exact_mod_cast logFactor_pos _
  push_cast
  linarith

/-- The list of attempted caps from a current cap g, and the actual
number of discarded singletons. Each full trial discards exactly 2*g.
The last trial can be a miss, a partial trial or a full one. -/
inductive Doubles : ℕ → List ℕ → ℕ → Prop where
  | last {g a : ℕ} (stop : a ≤ g) : Doubles g [g] (2*a)
  | more {g d : ℕ} {l : List ℕ} (tail : Doubles (2*g) l d) :
      Doubles g (g::l) (2*g+d)

def roots (l : List ℕ) : ℝ := (l.map fun g => √(g:ℝ)).sum
@[simp] theorem roots_nil : roots [] = 0 := rfl
@[simp] theorem roots_cons (g : ℕ) (l : List ℕ) :
    roots (g::l) = √(g:ℝ) + roots l := rfl
@[simp] theorem roots_append (l u : List ℕ) :
    roots (l++u) = roots l + roots u := by simp [roots]

theorem roots_nonneg (l : List ℕ) : 0 ≤ roots l := by
  induction l <;> simp only [roots_nil,roots_cons] <;> positivity

theorem sqrt_step (g : ℕ) : 4*√(g:ℝ) ≤ 3*√(↑(2*g):ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) g]

theorem Doubles.geometric {g d : ℕ} {l : List ℕ} (x : Doubles g l d) :
    roots l + 3*√(g:ℝ) ≤ 4*√(↑(g+d):ℝ) ∧ l.sum ≤ g+d := by
  induction x with
  | @last g a _ =>
    have h : √(g:ℝ) ≤ √(↑(g+2*a):ℝ) :=
      sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_add_right _ _))
    simp only [roots_cons,roots_nil,List.sum_cons,List.sum_nil]
    exact ⟨by linarith, by omega⟩
  | @more g d l _ ih =>
    have h : √(↑(2*g+d):ℝ) ≤ √(↑(g+(2*g+d)):ℝ) :=
      sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_add_left _ _))
    rw [roots_cons,List.sum_cons]
    exact ⟨by linarith only [sqrt_step g,h,ih.1], by have := ih.2; omega⟩

theorem Doubles.bounds {d : ℕ} {l : List ℕ} (x : Doubles 1 l d) :
    roots l ≤ 4*√(1+(d:ℝ)) ∧ l.sum ≤ 1+d := by
  obtain ⟨a,b⟩ := x.geometric
  push_cast at a
  rw [Real.sqrt_one] at a
  exact ⟨by linarith,b⟩

theorem sqrt_trade {d t h : ℝ} (hd : 0 ≤ d) (ht : 0 < t) (hh : 0 < h) :
    √d ≤ t/h + h * (d/t) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt hd]
  have u : t/h * (h * (d/t)) = d := by field_simp
  nlinarith [sq_nonneg (t/h - h * (d/t))]

/-- All attempts, including the last failed trial, paid from area and
the telescoping harmonic potential. -/
theorem Doubles.visit {t s : ℕ} {h : ℝ} {l : List ℕ}
    (x : Doubles 1 l (t-s)) (sub : s ≤ t) (hh : 0 < h) (big : h ≤ t) :
    roots l ≤ 8*((t:ℝ)/h) + 4*h*(harm t - harm s) := by
  have tp := hh.trans_le big
  have den : (1:ℝ) ≤ (t:ℝ)/h := (one_le_div hh).mpr big
  have v : √(1+(↑(t-s:ℕ):ℝ)) ≤ 1+√(↑(t-s:ℕ):ℝ) := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by
      nlinarith [sq_sqrt (show 0 ≤ (↑(t-s:ℕ):ℝ) by positivity),
        sqrt_nonneg (↑(t-s:ℕ):ℝ)]⟩
  have w := sqrt_trade (d:=(↑(t-s:ℕ):ℝ)) (by positivity) tp hh
  have q := mul_le_mul_of_nonneg_left (harm_drop sub) hh.le
  linarith only [x.bounds.1,den,v,w,q]

end NR15.Cost
