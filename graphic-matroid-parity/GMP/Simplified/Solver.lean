import GMP.Simplified.Prepare

/-!
# A single bound using the original and the simplified dimensions

The program begins by grouping equal pair types. Only then does it
scan greedily. The same execution satisfies the bound on the original
input and the sharper bound after removing repetitions and unused
vertices. The charge includes the output mask on the original labels.
-/

namespace GMP

open Execution Execution.Expansion

def SimplifiedStatement : Prop :=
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
        (z.2.length : ℝ) ≤ C * min (if n = 0 then 1 else
          (n : ℝ) + (m : ℝ) * Real.sqrt n * Real.log (2 * (n : ℝ)))
            (Simplified.price (Endpoints.graph h)) ∧
        ∀ v e q : ℕ, q ≤ v*visits p.base (n,a) + e*z.2.length →
          ((z.2.length+q : ℕ) : ℝ) ≤
            (C + ((v*nodes p.base+e : ℕ) : ℝ)*(C+1))*Simplified.rate (Endpoints.graph h)

theorem simplified_of_reduced {p : Solver} {C : ℝ} (nn : 0 ≤ C)
    (valid : Reduction.ArrayCode.Reduced p C) : SimplifiedStatement := by
  obtain ⟨_,_,pos,base⟩ := Simplified.scalar nn valid
  obtain ⟨q,small,rows,defined,B,good,correct⟩ := Simplified.prepare pos base
  refine ⟨Bounded.syntax_checked _,q,small,rows,fun x => ⟨defined x,q.safe_unique x⟩,
    3*B/2,by positivity,?_⟩
  intro n m a h
  obtain ⟨z,run,unique⟩ := q.safe_unique (n,a)
  have eq := (Code.safe_result run).1
  have ok := correct (Endpoints.graph h)
  rw [Endpoints.roundtrip h] at ok
  obtain ⟨size,best,price⟩ := ok
  refine ⟨z,⟨run,?_,?_,q.safe_charge run (Simplified.one_le _) good price⟩,
    fun y hy => unique y hy.1⟩
  · rw [eq]
    exact size
  rw [eq]
  simpa only [Instance.Maximum,Instance.Feasible,Instance.forest_iff_no_cycle] using best

end GMP
