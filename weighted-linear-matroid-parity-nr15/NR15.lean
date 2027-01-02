import NR15.Route.Build

/-!
# Weighted linear matroid parity

The input consists of the original matrix, one signed integer weight
per pair and the array of column identifiers.  The program is independent
of the dimensions, the pairing, the weights and the upper bound W.
The cost is for the entire computation, including reading the pairing
and producing the Boolean selection mask.  The integer logarithm
`logFactor k` is `Nat.log 2 (k + 2)`.
-/

set_option autoImplicit false
noncomputable section
namespace NR15

open NR53 NR53.Paired NR53.Phase Finset Matrix

/-- Maximum-weight independent union of pairs in
`O(n r^(3/2+ε) polylog(n+r) log(2+W))` elementary operations. -/
theorem weighted_linear_matroid_parity (F : Type) [Field F] [DecidableEq F]
    (ε : ℝ) (pos : 0 < ε) :
  ∃ (program : Flow F (Data F) (Mem Bool)) (C d : ℕ), 0 < C ∧
    ∀ (r p n : ℕ) (A : Matrix (Fin r) (Fin n) F) (w : Fin p → ℤ)
      (π : Fin p × Bool ≃ Fin n) (W : ℕ), (∀ i, (w i).natAbs ≤ W) →
    ∃! result : Mem Bool × ℕ,
      program.Returns (data A w π) result.1 result.2 ∧
      program.Audited 0 (data A w π) ∧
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
        (result.2 : ℝ) ≤ (C : ℝ) * (n : ℝ) * (r : ℝ) ^ ((3 : ℝ)/2 + ε) *
          (logFactor (n + r) : ℝ)^d * (logFactor W : ℝ) :=
  solved F ε pos

end NR15

