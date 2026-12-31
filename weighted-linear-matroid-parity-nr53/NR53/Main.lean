import NR53.LapwingCartSolved
import NR53.TieLabOutputExplicit
import NR53.TieLabPairPaper

/-! Weighted linear matroid parity for every positive excess exponent. The public theorem is
`NR53.weighted_linear_matroid_parity`. It includes the program and its audited time bound. -/
set_option autoImplicit false
noncomputable section
namespace NR53

open Branched.Rescan.Outer
open Finset Matrix

/-- In the paired layout, each answer bit is written explicitly when the row count is positive. -/
theorem weighted_parity_layout (F : Type) [Field F] [DecidableEq F]
    (ε : ℝ) (h : 0 < ε) : Flow.ExplicitGoal F ε :=
  solve_explicit h (MiddleRun.Quiet.solved F)

/-- The original input layout, with an exact accounting for the final output pass. -/
theorem weighted_parity_execution (F : Type) [Field F] [DecidableEq F]
    (ε : ℝ) (h : 0 < ε) : Paired.Statement F ε :=
  Paired.explicit h (weighted_parity_layout F ε h)

/-- Weighted linear matroid parity in the unit-cost arithmetic and comparison model.

For every fixed field and positive ε a single deterministic program works for all
matrix dimensions, arbitrary input pairings and signed integer weights, including
ties and negative weights. The selected original columns have full column rank.
Every feasible set has weight at most that of the returned set. In positive dimensions, the time
in this run is at most C n r^(5/3+ε) L(n+r)^d L(W), for L(z) = floor(log₂(z+2)).
At a zero dimension it returns the empty set in constant time. -/
theorem weighted_linear_matroid_parity (F : Type) [Field F] [DecidableEq F]
    (ε : ℝ) (h : 0 < ε) :
  ∃ (program : Flow F (Paired.Data F) (Mem Bool)) (C d : ℕ), 0 < C ∧
    ∀ (r p n : ℕ) (A : Matrix (Fin r) (Fin n) F) (w : Fin p → ℤ)
      (π : Fin p × Bool ≃ Fin n) (W : ℕ), (∀ i, (w i).natAbs ≤ W) →
    ∃! result : Mem Bool × ℕ,
      program.Returns (Paired.data A w π) result.1 result.2 ∧
      program.Audited 0 (Paired.data A w π) ∧
      let J := univ.filter (fun i : Fin p => result.1 i.val)
      let columns (K : Finset (Fin p)) :=
        A.submatrix id (fun j : ↥K × Bool => π (j.1.val, j.2))
      (columns J).rank = 2 * J.card ∧
      (∀ K : Finset (Fin p), (columns K).rank = 2 * K.card →
        ∑ i ∈ K, w i ≤ ∑ i ∈ J, w i) ∧
      (∀ i : ℕ, p ≤ i → result.1 i = false) ∧
      if r = 0 ∨ n = 0 then
        result.2 ≤ C ∧ J = ∅ ∧ result.1 = (fun _ => false)
      else
        (result.2 : ℝ) ≤ (C : ℝ) * (n : ℝ) * (r : ℝ) ^ ((5 : ℝ)/3 + ε) *
          (logFactor (n + r) : ℝ)^d * (logFactor W : ℝ) :=
  (weighted_parity_execution F ε h).paper

/-- In particular, the finite-field specification for the paired input representation. -/
theorem weighted_linear_matroid_parity_target : Flow.Target :=
  fun F _ _ _ ε h => (weighted_parity_layout F ε h).goal

end NR53
