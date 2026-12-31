import NR53.TieLabPairRun
import NR53.TieLabOutputGoal

/-! Specify the single program including paid rearrangement, search, and physical output. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Paired
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
    {r p n W : ℕ} {ε : ℝ}

/-- The executable has three stages. It reads an arbitrary column numbering into a
paired matrix, runs the weighted search, then writes the membership bits in order of
the original pair identifiers. A legal numbering is any bijection from pair and leg
to original column. The bijection itself is represented by the last input array. -/
def Statement (F : Type) [Field F] [DecidableEq F] (ε : ℝ) : Prop :=
  ∃ (order : Code F (Data F) (Input F)) (search : Flow F (Input F) (Mem Bool))
    (B C d : ℕ), 0 < C ∧
    (∀ x, (order.run x).1 = arrange x ∧
      (order.run x).2 ≤ B*cells x.1.rows x.1.pairs) ∧
    ∀ (r p n : ℕ) (A : Matrix (Fin r) (Fin n) F) (w : Fin p → ℤ)
      (π : Fin p × Bool ≃ Fin n) (W : ℕ), (∀ i, (w i).natAbs ≤ W) →
      let x := data A w π
      let base := order.run x
      let task := search.run 0 base.1
      let copies := if 0 < r then p else 0
      ∃! result : Mem Bool × ℕ,
        (Flow.seq (.core order) (Flow.materialize search)).Returns x result.1 result.2 ∧
        Optimal (A.submatrix id π) w (univ.filter (fun i : Fin p => result.1 i.val)) ∧
        Within ε C d r p W result.2 ∧
        result.1 = tab false copies task.val ∧
        result.2 = base.2 + (task.ticks + (8 + copies*(task.extra+4)))

end NR53.Paired
