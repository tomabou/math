import UFields
import URational
import UTermination

/-!
# Termination, output and trace weight of a typed program

These facts form the interface between the algebraic subroutines
and the instruction-by-instruction simulation of a command.
-/
set_option autoImplicit false
namespace SymbolicRank.Uniform
open Edmonds

abbrev Algorithm := (m n p : ℕ) → Job (Answer m n p)

variable {F α : Type} [Field F] [DecidableEq F]

/-- Termination, the actual cost, well-definedness, space and output
of the same computation. The finite execution needs no height oracle. -/
def Verified (code : Job α) (s : Tape F) (bound : ℕ) (P : α → Prop) : Prop :=
  ∃ t a e, Stops code s t a e ∧ e.weight ≤ bound ∧
    t.data.size = s.data.size + e.gates ∧ P a

theorem Checks.verified [Height F] {code : Job α} {s : Tape F} {c H : ℕ} {P : α → Prop}
    (a : Checks s code c H (fun _ v => P v)) : Verified code s c P := by
  obtain ⟨e,stop⟩ := code.stops s a.safe
  have eq := stop.agrees
  exact ⟨_,_,_,stop,eq.2.2.1.ge.trans a.cost,eq.2.2.2.2,a.post⟩

end SymbolicRank.Uniform
