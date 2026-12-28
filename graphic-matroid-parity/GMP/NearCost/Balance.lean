import GMP.NearCost.Tasks
import GMP.NearCost.Invoice

/-!
# A single prepayment for all days of a near batch

The cap is the maximum number of successful days. Allowing one more
day covers installation. The credits for the two engine schedules are
accounted for separately by the expense theorem.
-/

namespace GMP.NearCost

open GMP.Panels

variable {W E : Type}

attribute [local irreducible] Capped.cap Time.size Press.width Thick.radix Time.width

theorem tasks_total (F : Thick.Device W E) (c D : ℕ) :
    ∃ A : ℕ, ∀ {n m k}, Budget.Shape n m k →
      Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ) →
      let cap := Capped.cap n k
      (cap+1)*tasks F n k cap c D ≤ A*m := by
  obtain ⟨J,r,day⟩ := tasks_bound F c D
  obtain ⟨L,dense⟩ := Tour.Quick.dense r
  refine ⟨J*L,?_⟩
  intro n m k sh lo
  let t := Capped.cap n k
  have bound := dense sh lo
  change weight n r * ((2*k+1)*Time.size n (2*k+1)^140) ≤ L*m at bound
  rw [size sh lo] at bound
  refine (Nat.mul_le_mul_left (t+1) (day n k t)).trans ?_
  rw [Nat.mul_left_comm (t+1) J,Nat.mul_left_comm (t+1) (weight n r),Nat.mul_assoc J L]
  exact Nat.mul_le_mul_left _
    ((Nat.mul_le_mul_left (weight n r) (days_count k t)).trans bound)

theorem daily_bound (F : Thick.Device W E) (c C e D : ℕ) :
    ∃ A : ℕ, ∀ {n m k}, Budget.Shape n m k →
      Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ) →
      let cap := Capped.cap n k
      (cap+1)*daily F n k cap c C e D ≤ A*m := by
  obtain ⟨A,work⟩ := tasks_total F c D
  obtain ⟨B,quick⟩ := Tour.Quick.fund C e
  refine ⟨A+B,?_⟩
  intro n m k sh lo
  dsimp only
  rw [daily_eq,Nat.mul_add,Nat.add_mul A B m]
  exact Nat.add_le_add (work sh lo) (quick sh lo)

end GMP.NearCost
