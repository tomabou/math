import NR53.TieLabPairExplicit
import NR53.InitLabReadAudit

/-! The original-column rank criterion, maximum weight and time in one execution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Paired
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
    {r p n W : ℕ} {ε : ℝ}

/-- Select original pair numbers of maximum total weight subject to
linear independence of their original columns. The time bound includes
input rearrangement and writing the Boolean answer. -/
def Paper (F : Type) [Field F] [DecidableEq F] (ε : ℝ) : Prop :=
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
        (result.2 : ℝ) ≤ (C : ℝ) * (n : ℝ) * (r : ℝ) ^ ((5 : ℝ)/3 + ε) *
          (logFactor (n + r) : ℝ)^d * (logFactor W : ℝ)

theorem Statement.paper (s : Statement F ε) : Paper F ε := by
  obtain ⟨order, search, _, C, d, pos, _, spec⟩ := s
  refine ⟨.seq (.core order) (Flow.materialize search), C, d, pos, ?_⟩
  intro r p n A w π W hw
  obtain ⟨⟨y,t⟩, ⟨run, ⟨rank, best⟩, fee, output, _⟩, _⟩ := spec r p n A w π W hw
  dsimp only at output
  refine ⟨(y,t), ⟨run, run.audited, rank, best, ?_, ?_⟩,
    fun _ h => Prod.ext (Flow.unique h.1 run).1 (Flow.unique h.1 run).2⟩
  · intro i hi
    change y i = false
    rw [output]
    simp [tab, show ¬ i < (if 0 < r then p else 0) by split <;> omega]
  have size := pair_count π
  unfold Within at fee
  by_cases zero : r = 0 ∨ n = 0
  · rw [ite_eq_left zero]
    rw [ite_eq_left (show r = 0 ∨ p = 0 by omega)] at fee
    have empty : y = (fun _ => false) := by
      rw [output, show (if 0 < r then p else 0) = 0 by split <;> omega]
      funext i
      simp [tab]
    exact ⟨fee, by simp [empty], empty⟩
  rw [ite_eq_right zero]
  rw [ite_eq_right (show ¬ (r = 0 ∨ p = 0) by omega)] at fee
  simpa only [size, Nat.cast_mul, Nat.cast_ofNat] using fee

end NR53.Paired
