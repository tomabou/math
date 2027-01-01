import FastLDMI.Blocking.Pipe.Scalar.Seek

/-! Every decrement consumes precisely one unit of the pointer potential. A final unsuccessful inspection or a hit costs a single further unit. -/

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

def unitPrice (z : ℕ) := 100*(z+1)

theorem seek_time (g : A.shallow r) :
    (seek A F u m k c).cost + unitPrice r*(seek A F u m k c).value.pos ≤
      unitPrice r + unitPrice r*k := by
  induction k generalizing c with
  | zero => simp only [seek,unitPrice,mul_zero];scalar_charges
  | succ k ih =>
    rw [seek,mul_add,mul_one]
    split
    next ok =>
      have z := A.check_time F u ⟨k,ok⟩ g
      split
      · simp only [unitPrice,mul_add,mul_one];scalar_charges
      simp only
      split
      · simp only [unitPrice,mul_add,mul_one];scalar_charges
      have y := ih (c:=c-m)
      simp only [unitPrice] at y ⊢
      scalar_charges
    · simp only [unitPrice,mul_add,mul_one];scalar_charges

theorem zero_full (a : Search A F u 0 k c a₀) :
    a₀.dest = none ↔ a₀.pos = 0 := by
  refine ⟨fun h => (a.halted h).resolve_right (Nat.not_lt_zero _),?_⟩
  intro t
  cases h : a₀.dest with
  | none => rfl
  | some j =>
    have y := (a.points _ h).2
    omega

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
