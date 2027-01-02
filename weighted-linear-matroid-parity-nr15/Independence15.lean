import NR15

/-!
An external specification using linear independence of the original
columns.  The order of the columns within a chosen set is indexed by
the subtype of chosen pairs and a Boolean side, even in empty dimensions.
-/
set_option autoImplicit false
noncomputable section
namespace NR15
open NR53 NR53.Paired NR53.Phase Finset Matrix

/-- Full column rank is equivalent to independence of the two columns
from each chosen pair, with the original row and column coordinates. -/
theorem paired_rank_iff_linearIndependent {F : Type} [Field F] {r p n : ℕ}
    (A : Matrix (Fin r) (Fin n) F) (π : Fin p × Bool ≃ Fin n) (K : Finset (Fin p)) :
    (A.submatrix id (fun j : ↥K × Bool => π (j.1.val, j.2))).rank = 2 * K.card ↔
      LinearIndependent F (fun j : ↥K × Bool => fun i => A i (π (j.1.val, j.2))) := by
  rw [Matrix.rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Set.finrank]
  rw [Nat.mul_comm]
  exact eq_comm

/-- Reinterpret the feasibility clause in the main theorem.  The program,
its cost, the read audit and the uniqueness of the run are unchanged. -/
theorem weighted_parity_independent (F : Type) [Field F] [DecidableEq F]
    (ε : ℝ) (pos : 0 < ε) :
  ∃ (program : Flow F (Data F) (Mem Bool)) (C d : ℕ), 0 < C ∧
    ∀ (r p n : ℕ) (A : Matrix (Fin r) (Fin n) F) (w : Fin p → ℤ)
      (π : Fin p × Bool ≃ Fin n) (W : ℕ), (∀ i, (w i).natAbs ≤ W) →
    ∃! result : Mem Bool × ℕ,
      program.Returns (data A w π) result.1 result.2 ∧
      program.Audited 0 (data A w π) ∧
      let J := univ.filter (fun i : Fin p => result.1 i.val)
      LinearIndependent F (fun j : ↥J × Bool => fun i => A i (π (j.1.val, j.2))) ∧
      (∀ K : Finset (Fin p),
        LinearIndependent F (fun j : ↥K × Bool => fun i => A i (π (j.1.val, j.2))) →
        ∑ i ∈ K, w i ≤ ∑ i ∈ J, w i) ∧
      (∀ i : ℕ, p ≤ i → result.1 i = false) ∧
      if r = 0 ∨ n = 0 then
        result.2 ≤ C ∧ J = ∅ ∧ result.1 = (fun _ => false)
      else
        (result.2 : ℝ) ≤ (C : ℝ) * (n : ℝ) * (r : ℝ) ^ ((3 : ℝ)/2 + ε) *
          (logFactor (n + r) : ℝ)^d * (logFactor W : ℝ) := by
  simpa only [paired_rank_iff_linearIndependent] using
    weighted_linear_matroid_parity F ε pos

#print axioms paired_rank_iff_linearIndependent
#print axioms weighted_parity_independent

end NR15
