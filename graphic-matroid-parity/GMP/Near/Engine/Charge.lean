import GMP.Near.Engine.Launch
import GMP.Time.Units

/-!
# Cost of all epochs and queries of one catalog

A release is charged together with the corresponding activation.
The setup fee includes computing the physical plan.
-/

namespace GMP.Near.Engine

variable {k : ℕ} {x : Batch k} {J m c d i j : ℕ}

namespace Batch

def expense (x : Batch k) (J i j : ℕ) :=
  (J+32)*x.amount + i*(x.epoch J+1) + j*x.fee J

theorem room (x : Batch k) : x.b ≤ x.amount :=
  (Nat.le_self_pow (by decide : 99 ≠ 0) x.b).trans
    ((Scale.pad x.pos _ _ _).trans (Nat.le_add_left _ _))

theorem start_price (x : Batch k) (h : 0 < J) :
    (J+32)*x.amount ≤ 33*(J*x.amount) := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem epoch_price (h : 0 < J) (hi : i ≤ c*x.b) :
    i*(x.epoch J+1) ≤ 2*c*(J*x.amount) := by
  have one : x.b ≤ J*x.amount := x.room.trans (Nat.le_mul_of_pos_left _ h)
  have many : x.b*x.epoch J ≤ J*x.amount := Nat.mul_div_le ..
  refine (Nat.mul_le_mul_right _ hi).trans ?_
  rw [Nat.mul_assoc,Nat.mul_succ,Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem query_price (J : ℕ) (hn : 0 < x.n) (hj : j ≤ c*m) :
    j*x.fee J ≤ 2*c*(J*(m*Time.width x.n)) := by
  have hw : Near.width x.n ≤ 2*Time.width x.n := by
    have := Time.width_pos hn
    unfold Near.width
    omega
  refine (Nat.mul_le_mul hj (Nat.mul_le_mul_left J hw)).trans_eq ?_
  ac_rfl

end Batch

def coefficient (c : ℕ) := (33+2*c)*Scale.factor c + 2*c

theorem total (size : Scale.Size x.s x.r m x.level c) (h : 0 < J)
    (hi : i ≤ c*x.b) (hj : j ≤ c*m) :
    x.expense J i j ≤ coefficient c * (J*(m*Time.width x.n)) := by
  rw [Batch.expense,coefficient,Nat.add_mul ((33+2*c)*Scale.factor c)]
  refine Nat.add_le_add ?_ (Batch.query_price _ size.positive hj)
  rw [Nat.mul_assoc,Nat.mul_left_comm (Scale.factor c) J]
  refine (Nat.add_le_add (x.start_price h) (Batch.epoch_price h hi)).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size.cost)

end GMP.Near.Engine

namespace GMP.Near.Engine

variable {k : ℕ} {x : Batch k} {m c d i j A : ℕ}

def multiplier (n ℓ d : ℕ) :=
  if Time.size n ℓ ^ 10000 ≤ Time.width n then 1 else Time.levels n ℓ ^ d

theorem low (n m d ℓ : ℕ) :
    ((m * Time.width n * multiplier n ℓ d : ℕ) : ℝ) ≤ Time.qUnit n m d ℓ := by
  have hw := Time.W_nonneg n
  have ht : 0 ≤ Time.search n m ℓ := by
    have := Time.scale_nonneg n (1/4)
    unfold Time.search
    positivity
  refine le_trans ?_ (le_add_of_nonneg_left ht)
  by_cases z : Time.size n ℓ ^ 10000 ≤ Time.width n
  · simp only [multiplier,ite_eq_left z,Time.W,Nat.mul_one,Nat.cast_mul]
    exact le_rfl
  simp only [multiplier,ite_eq_right z,Nat.cast_mul,Nat.cast_pow]
  apply le_add_of_nonneg_right
  have := Time.scale_nonneg n (4/5)
  positivity

private theorem conditional (p : Prop) [Decidable p] (A u : ℕ) :
    (if decide p then A else A*u) = A*(if p then 1 else u) := by
  by_cases h : p <;> simp [h]

set_option exponentiation.threshold 10000 in
theorem Batch.eq (x : Batch k) (A d : ℕ) :
    x.allowance A d = A*multiplier x.n x.level d :=
  conditional (x.b^10000 ≤ Time.width x.n) A (x.height^d)

theorem Batch.positive (x : Batch k) (ha : 0 < A) (d : ℕ) : 0 < x.allowance A d := by
  rw [x.eq]
  apply Nat.mul_pos ha
  unfold multiplier
  split
  · decide
  · exact pow_pos (Scale.levels_pos _ _) _

theorem charge (size : Scale.Size x.s x.r m x.level c) (A d : ℕ) (ha : 0 < A)
    (hi : i ≤ c*x.b) (hj : j ≤ c*m) :
    (x.expense (x.allowance A d) i j : ℝ) ≤
      ((coefficient c * A : ℕ) : ℝ) * Time.qUnit x.n m d x.level := by
  have h := total size (x.positive ha d) hi hj
  rw [x.eq] at h
  have eq : coefficient c*(A*multiplier x.n x.level d*(m*Time.width x.n)) =
      coefficient c*A*(m*Time.width x.n*multiplier x.n x.level d) := by
    rw [Nat.mul_assoc A,Nat.mul_comm (multiplier x.n x.level d),Nat.mul_assoc (coefficient c)]
  rw [eq] at h
  rw [x.eq]
  refine le_trans (Nat.cast_le.mpr h) ?_
  rw [Nat.cast_mul (coefficient c*A)]
  exact mul_le_mul_of_nonneg_left (low _ _ _ _) (Nat.cast_nonneg _)

end GMP.Near.Engine
