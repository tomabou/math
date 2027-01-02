import Elementary15.Exact
import NaturalLog15
import Independence15

/-!
# Weighted linear matroid parity with elementary cost derivations

The feasible sets are stated using the original columns. The running
time is the charge in an inductive derivation, with no incoming read
reserve. The rules live in Elementary15.Rules, Elementary15.Recipe and
Elementary15.Flow. The exact equivalence with the original accounting
interpreter is Elementary.returns_iff.
-/
set_option autoImplicit false
noncomputable section
namespace NR15
open NR53 NR53.Paired Finset Matrix

/-- One program works for all dimensions, all pairings and all signed
integer weights. The bounds use the natural logarithm. -/
theorem weighted_linear_matroid_parity_elementary (F : Type) [Field F] [DecidableEq F]
    (ε : ℝ) (pos : 0 < ε) :
  ∃ (program : Flow F (Data F) (Mem Bool)) (C : ℝ) (d : ℕ), 0 < C ∧
    ∀ (r p n : ℕ) (A : Matrix (Fin r) (Fin n) F) (w : Fin p → ℤ)
      (π : Fin p × Bool ≃ Fin n) (W : ℕ), (∀ i, (w i).natAbs ≤ W) →
    ∃! result : Mem Bool × ℕ,
      (∃ b, Elementary.Run program 0 (data A w π) result.1 result.2 b) ∧
      program.Audited 0 (data A w π) ∧
      let J := univ.filter (fun i : Fin p => result.1 i.val)
      LinearIndependent F (fun j : ↥J × Bool => fun i => A i (π (j.1.val, j.2))) ∧
      (∀ K : Finset (Fin p),
        LinearIndependent F (fun j : ↥K × Bool => fun i => A i (π (j.1.val, j.2))) →
        ∑ i ∈ K, w i ≤ ∑ i ∈ J, w i) ∧
      (∀ i : ℕ, p ≤ i → result.1 i = false) ∧
      if r = 0 ∨ n = 0 then
        (result.2:ℝ) ≤ C ∧ J = ∅ ∧ result.1 = (fun _ => false)
      else
        (result.2 : ℝ) ≤ C * (n : ℝ) * (r : ℝ) ^ ((3 : ℝ)/2 + ε) *
          Real.log ((n:ℝ) + r)^d * Real.log (2+(W:ℝ)) := by
  simpa only [paired_rank_iff_linearIndependent, Elementary.returns_iff] using
    weighted_linear_matroid_parity_log F ε pos

end NR15
