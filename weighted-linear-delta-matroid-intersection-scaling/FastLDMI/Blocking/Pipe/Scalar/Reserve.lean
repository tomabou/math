import FastLDMI.Blocking.Pipe.Scalar.Debit

/-! Unawarded roots have small residual. A root already chosen has no incoming transfer, so it can retain at most its own initial credit. -/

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

variable {choice other : Option (Fin n)} {offer : Bid n}

variable {α₀ α₁ : Sweep n}

variable {β₀ β₁ β₂ : Plan n}

def demanded (S D : Finset (Fin n)) (q : CursorMap n) :=
  (S \ D).filter (fun j => q j = 0)

def reserve (m C : ℕ) (S D : Finset (Fin n)) (q : CursorMap n) :=
  m*n + m*n*(demanded S D q).card + C*(S ∩ D).card

theorem Finished.empty (a : Finished A F U m β₀ α₀) (y : u ∈ β₀.D) :
    α₀.out u ≤ β₀.h u := by
  have t : flow α₀.links α₀.out univ u = 0 := by
    refine sum_eq_zero (fun j _ => ?_)
    have z : α₀.links j ≠ some u := fun g =>
      (mem_sdiff.mp ((a.atIndex j).points _ g).1.1).2 y
    simp [edge,z]
  have g := a.balanced u
  omega

theorem residual (t : Obstruction A F U p β₀.D S q) (v : Tentative A F U p C β₀)
    (a : Finished A F U m β₀ α₀) (y : α₀.pick = none) (j : Fin n) (z : j ∈ S) :
    (if α₀.links j = none then α₀.out j else 0) ≤
    m + (if j ∉ β₀.D ∧ q j = 0 then m*n else 0) + if j ∈ β₀.D then C else 0 := by
  split
  next e =>
    by_cases d : j ∈ β₀.D
    · have l := (a.empty d).trans (v.limit j)
      rw [if_pos d];omega
    rcases (a.atIndex j).halt y (mem_sdiff.mpr ⟨t.small z,d⟩) e with k|⟨k,l⟩
    · omega
    have z0 : q j = 0 := Nat.eq_zero_of_le_zero (le_trans (t.lower v a Subset.rfl j z) k.le)
    rw [if_pos ⟨d,z0⟩]
    omega
  exact Nat.zero_le _

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
