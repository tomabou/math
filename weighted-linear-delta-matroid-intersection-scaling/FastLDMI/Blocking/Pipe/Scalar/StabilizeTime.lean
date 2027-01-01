import FastLDMI.Blocking.Pipe.Scalar.StabilizeCorrect

/-! Inductively charge the same recursive execution. Besides the energy consumed, only one final count of unresolved vertices is needed. -/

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

theorem stack {group u v base full x y z : ℕ} (p : full ≤ u + v)
    (a : u*group*n + y ≤ x) (d : v*group*n + z ≤ base + y) :
    full*group*n + z ≤ base + x := by
  have g := Nat.mul_le_mul_right n (Nat.mul_le_mul_right group p)
  rw [add_mul,add_mul] at g
  omega

theorem stabilize_time (g : Available ω₀ t δ) (v : ScaleOK ω₀ t r)
    (a : Answers ω₀ χ) (e : Faithful A R χ x₀) (h : A.shallow r) :
    (ω₀.stabilize A k x₀).cost*ω₀.table.group*n +
      8100000*(t*ω₀.steps)*energy ω₀.table.group (ω₀.stabilize A k x₀).value ≤
    110*(n+1)*ω₀.table.group*n + 8100000*(t*ω₀.steps)*energy ω₀.table.group x₀ := by
  induction k generalizing x₀ with
  | zero =>
    simp only [stabilize]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by scalar_charges))) _
  | succ k ih =>
    have q := activeCount_time (U:=x₀.ask)
    simp only [stabilize,activeCount_eq]
    split
    next d =>
      simp only
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by scalar_charges))) _
    next d =>
      have z := card_pos.mp (Nat.pos_of_ne_zero d)
      have b := cycle_ok g a e z
      have y := ih b.second.faithful
      simp only
      exact stack (by scalar_charges) (cycle_funds g v a e z h) y

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
