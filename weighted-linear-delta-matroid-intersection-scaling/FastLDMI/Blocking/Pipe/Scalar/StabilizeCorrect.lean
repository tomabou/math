import FastLDMI.Blocking.Pipe.Scalar.Stabilize

/-! Fuel cannot be exhausted before all true statuses and final crossing decisions have been recovered. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {x₀ x₁ x₂ : Pulse n} {χ θ δ₀ : CursorMap n} {L : Finset (Fin n)}

open Pointer
variable {N : ℕ}

namespace Inquiry

variable {ω₀ : Inquiry n N V W K}

structure Stable (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n)
    (x y : Pulse n) : Prop where
  shift : Shift A R χ x y
  live : y.live = R
  done : y.ask = ∅

theorem stabilize_ok (g : Available ω₀ t δ) (a : Answers ω₀ χ)
    (e : Faithful A R χ x₀) (l : meter ω₀.table.group x₀ < k*(ω₀.table.group*n)) :
    Stable A R χ x₀ (ω₀.stabilize A k x₀).value := by
  induction k generalizing x₀ with
  | zero => simp at l
  | succ k ih =>
    simp only [stabilize,activeCount_eq]
    split
    next d =>
      have y := card_eq_zero.mp d
      have w : x₀.live = R := by
        refine Subset.antisymm ?_ e.safe
        simpa only [y,sdiff_empty] using e.known
      exact ⟨Shift.refl ..,w,y⟩
    next d =>
      have z := card_pos.mp (Nat.pos_of_ne_zero d)
      have h := cycle_ok g a e z
      have v := h.progress g.cost.grouped z
      rw [Nat.succ_mul] at l
      have t := ih h.second.faithful (by omega)
      exact ⟨h.shift.trans t.shift,t.live,t.done⟩

theorem solve_ok (g : Available ω₀ t δ) (a : Answers ω₀ χ)
    (e : Faithful A R χ x₀) (d : 0 < n) :
    Stable A R χ x₀ (ω₀.solve A x₀).value :=
  stabilize_ok g a e (fuel e.bounded g.cost.grouped d)

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
