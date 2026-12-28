import WeightedEdmonds.Algorithm.Composition
import WeightedEdmonds.Model.BitLengths

/-!
# Strongly polynomial weighted commutative determinant degree

Fix just the rank bound d. One deterministic program works for all
fields and all dimensions. The input is C, A, w with the dimensions.
It includes no numeric bound, advice, factorization or rank witness.

The output and the count are projections of a single chronological
execution. The trace also records each operand and result. Instrumenting
the execution with any height function does not change the answer or
the number of operations.
-/
noncomputable section
namespace WeightedEdmonds
open Cost Cost.Trace Cost.Transport RCost WScaling.Polynomial

theorem strong_degree (d : ℕ) :
    ∃ (p : Prog) (c t : ℕ),
      (∀ (K : Type) [Field K], ∀ x : Raw d K,
        let run := execute p (Strong.input x)
        ∃ z : Option ℤ,
          run.out = output K z ∧
          Degree (weightedPencil x.C x.A x.w).det z ∧
          run.events.length ≤ (x.n + x.m + 2)^c ∧
          run.Safe ∧
          (∀ H : K → ℕ, run.out = (p.run H (Strong.input x)).out ∧
            run.events.length = (p.run H (Strong.input x)).time) ∧
          (∀ e ∈ run.events, e.height (fun _ => 0) ≤ (x.size + 2)^t)) ∧
      (∀ x : Raw d ℚ,
        let run := execute p (Strong.input x)
        scalarBits run.out ≤ (inputBits x + 2)^t ∧
        ∀ e ∈ run.events, scalarBits e.arg ≤ (inputBits x + 2)^t ∧
          scalarBits e.result ≤ (inputBits x + 2)^t) := by
  obtain ⟨p,c,t,hp,hq⟩ := UFast.strong d
  refine ⟨p,c,t+3,?_,?_⟩
  · intro K _ x
    obtain ⟨z,ho,hd,hc,ht⟩ := hp K x
    rw [← plain_bits x] at ht
    have h := measured p x (fun _ => 0) (Nat.zero_le _) ht
    refine ⟨z,h.out.trans ho,hd,h.time.le.trans hc,execute_safe p _,?_,?_⟩
    · intro H
      exact ⟨(exact_run H p _).1,(exact_run H p _).2.1⟩
    · intro e he
      have hw := h.fits e he
      rw [plain_bits] at hw
      exact hw.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · intro x
    have h := measured p x Rational.height Rational.height_zero (hq x)
    refine ⟨rational_measure x h.value,?_⟩
    intro e he
    have hb := h.fits e he
    exact ⟨rational_measure x ((le_max_left ..).trans hb),
      rational_measure x ((le_max_right ..).trans hb)⟩

end WeightedEdmonds

#print axioms WeightedEdmonds.strong_degree
