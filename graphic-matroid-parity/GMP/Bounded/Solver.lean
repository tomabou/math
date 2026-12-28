import GMP.Bounded.Charge
import GMP.Bounded.Syntax
import GMP.Constants.Solver

/-!
# One uniform solver with checked library calls

Every ordinary access, including every access inside the sparse
library, is legal. The same scalar protocol covers all valid inputs,
including loops, parallel occurrences and the empty graph.
-/

namespace GMP

open Execution Execution.Expansion

def SafeAccessStatement : Prop :=
  Bounded.Library (ZMod 2) ∧
  ∃ p : GraphicCode, Constants.literals p = [] ∧ p.noFill = true ∧
    (∀ x, p.Defined x ∧ ∃! z, p.Safe x z) ∧
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n m : ℕ) (a : Array ℕ) (h : Endpoints.Valid n m a),
      ∃! z : Log (Array Bool), p.Safe (n,a) z ∧
        z.1.size = m ∧
        (let G := Endpoints.graph h
         let J := decode m z.1
         ¬G.HasCycle (Instance.positions J) ∧
           ∀ K, ¬G.HasCycle (Instance.positions K) → K.card ≤ J.card) ∧
        (z.2.length : ℝ) ≤ C * (if n = 0 then 1 else
          (n : ℝ) + (m : ℝ) * Real.sqrt n * Real.log (2 * (n : ℝ))) ∧
        ∀ v e q : ℕ, q ≤ v*visits p.base (n,a) + e*z.2.length →
          ((z.2.length+q : ℕ) : ℝ) ≤
            (C + ((v*nodes p.base+e : ℕ) : ℝ)*(C+1))*allowance n m

theorem safe_access_of_units (h : UnitLiteralStatement) : SafeAccessStatement := by
  obtain ⟨p,small,rows,defined,C,pos,execution,correct⟩ := h
  refine ⟨Bounded.syntax_checked _,p,small,rows,fun x => ⟨defined x,p.safe_unique x⟩,
    3*C/2,by positivity,?_⟩
  intro n m a valid
  obtain ⟨z,run,unique⟩ := p.safe_unique (n,a)
  have eq := (Code.safe_result run).1
  have ok := correct n m a valid
  simp only [execution] at ok
  obtain ⟨_,⟨rfl,size,best,price,_⟩,_⟩ := ok
  change ((p.eval (n,a)).2.length : ℝ) ≤ C*allowance n m at price
  have unit : 1 ≤ allowance n m := by
    by_cases zero : n = 0
    · simp [allowance,zero]
    have hn := Nat.pos_of_ne_zero zero
    rw [allowance_pos hn]
    exact le_trans (by exact_mod_cast hn) (Time.target_ge_vertices hn m)
  refine ⟨z,⟨run,?_,?_,p.safe_charge run unit pos price⟩,fun y hy => unique y hy.1⟩
  · rw [eq]
    exact size
  rw [eq]
  exact best

end GMP
