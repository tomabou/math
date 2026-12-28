import GMP.Solver.Main
import GMP.Execution.Expansion

/-!
# Structural routing costs on the same solver run

A visit is counted by `Expansion.visits` on the fixed-record procedure.
It includes each executed control node and the whole syntax of each
invoked read-only term. In particular this may overcount an unused arm
of a term. The event budget uses the fully expanded scalar trace.

The additional count occurs only in the estimate. It cannot influence
the program, its answer or the order of the events.
-/

namespace GMP

open Execution Execution.Expansion

namespace Execution.Code

variable {F X Y : Type} [Field F] [DecidableEq F]
  (p : Code F X Y) {x : X} {z : Log Y} {C R : ℝ}

/-- Allow up to `v` more operations per visit and `e` per scalar event.
The extra work may depend on the run and can vary from site to site. -/
theorem surcharge (run : p.Executes x z) (unit : 1 ≤ R)
    (price : (z.2.length : ℝ) ≤ C*R) (v e q : ℕ)
    (extra : q ≤ v*visits p.base x + e*z.2.length) :
    ((z.2.length+q : ℕ) : ℝ) ≤
      (C + ((v*nodes p.base+e : ℕ) : ℝ)*(C+1))*R := by
  have shorter := (p.operation_order x).1.length_le
  rw [(p.executes_iff x z).mp run] at shorter
  have seen : visits p.base x ≤ nodes p.base*(z.2.length+1) :=
    (Expansion.linear p.base x).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ shorter))
  let d := v*nodes p.base+e
  have work : q ≤ d*(z.2.length+1) := by
    unfold d
    rw [Nat.add_mul,Nat.mul_assoc]
    exact extra.trans (Nat.add_le_add (Nat.mul_le_mul_left v seen)
      (Nat.mul_le_mul_left e (Nat.le_succ _)))
  have bound : (q : ℝ) ≤ (d : ℝ)*((z.2.length : ℝ)+1) := by exact_mod_cast work
  change _ ≤ (C + (d : ℝ)*(C+1))*R
  rw [Nat.cast_add,add_mul,mul_assoc,add_mul,one_mul]
  exact add_le_add price (bound.trans (mul_le_mul_of_nonneg_left
    (add_le_add price unit) (Nat.cast_nonneg _)))

/-- A fixed allowance for routing the working tuple at every visit.
This includes structural transfers with empty traces. A fixed program
can choose the allowance to cover the largest local rearrangement. -/
theorem routing (run : p.Executes x z) (unit : 1 ≤ R)
    (price : (z.2.length : ℝ) ≤ C*R) (v : ℕ) :
    ((z.2.length+v*visits p.base x : ℕ) : ℝ) ≤
      (C + ((v*nodes p.base : ℕ) : ℝ)*(C+1))*R := by
  simpa only [Nat.add_zero] using
    p.surcharge run unit price v 0 (v*visits p.base x) (Nat.le_add_right _ _)

end Execution.Code

/-- The procedure, its original constant and its entire output trace
are fixed before either bookkeeping rate or the extra work is chosen. -/
def OverheadStatement : Prop :=
  ∃ p : GraphicCode, ∃ C : ℝ, 0 ≤ C ∧
    (∀ x z, p.Executes x z ↔ p.eval x = z) ∧
    ∀ (n m : ℕ) (a : Array ℕ) (h : Endpoints.Valid n m a),
      ∃! z : Log (Array Bool), p.Executes (n,a) z ∧
        z.1.size = m ∧
        (let G := Endpoints.graph h
         let J := decode m z.1
         ¬G.HasCycle (Instance.positions J) ∧
           ∀ K, ¬G.HasCycle (Instance.positions K) → K.card ≤ J.card) ∧
        (z.2.length : ℝ) ≤ C*allowance n m ∧
        ∀ v e q : ℕ, q ≤ v*visits p.base (n,a) + e*z.2.length →
          ((z.2.length+q : ℕ) : ℝ) ≤
            (C + ((v*nodes p.base+e : ℕ) : ℝ)*(C+1))*allowance n m

theorem overhead_of_main (h : MainStatement) : OverheadStatement := by
  obtain ⟨p,C,nonneg,execution,correct⟩ := h
  refine ⟨p,C,nonneg,execution,?_⟩
  intro n m a valid
  obtain ⟨z,⟨run,size,best,price⟩,_⟩ := correct n m a valid
  change (z.2.length : ℝ) ≤ C*allowance n m at price
  have unit : 1 ≤ allowance n m := by
    by_cases zero : n = 0
    · simp [allowance,zero]
    have hn := Nat.pos_of_ne_zero zero
    rw [allowance_pos hn]
    exact le_trans (by exact_mod_cast hn) (Time.target_ge_vertices hn m)
  refine ⟨z,⟨run,size,best,price,p.surcharge run unit price⟩,?_⟩
  intro y hy
  exact ((execution _ _).mp hy.1).symm.trans ((execution _ _).mp run)

end GMP
