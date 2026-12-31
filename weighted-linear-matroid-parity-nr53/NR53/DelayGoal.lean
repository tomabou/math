import NR53.DelayAudit
import NR53.Problem

/-! The requested unit-cost theorem for Flow programs, with unchanged input, optimality and time predicates. -/
set_option autoImplicit false
namespace NR53.Flow

def Goal (F : Type) [Field F] [DecidableEq F] (ε : ℝ) : Prop :=
  ∃ (program : Flow F (Input F) (Mem Bool)) (C d : ℕ), 0 < C ∧
    ∀ (x : Input F) (W : ℕ), x.bounded W →
      ∃! result : Mem Bool × ℕ, program.Returns x result.1 result.2 ∧
        x.correct result.1 ∧ Within ε C d x.rows x.pairs W result.2

def Target : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ε : ℝ), 0 < ε → Goal F ε

variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ}

end NR53.Flow
