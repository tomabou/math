import NR53.WireContact

/-! P.7 and W.10. Put the parts of the opposite color one
unit away. A positive integer slack pays for every crossing.
The extra wire itself is isolated. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] {A B C : Matrix I I F} {c : I → F}
  {j : I} {p s : I → ℤ} {a : I → I} {G : Set I} {d : ℕ}

variable {L : Set V} {D : Cuts E V} {i k : I}
  {w : I → ℤ} {root : I → I} {u t : ℤ} {m : V → F}

variable {b : I → I} {M : Matrix I I F → Matrix I I F}
variable {T : Board F I E V}
namespace Board
def dark (T : Board F I E V) (p : I → ℤ) :=
  {x | p (T.anchor x) % 2 = 1}

def finish (T : Board F I E V) (p : I → ℤ) (B : Matrix I I F) :=
  (T.install B).toFieldBook.decorate (T.dark p) 1 1 (-1) 0

variable (h : T.Valid s w root a p M)
include h

end Board
end NR53.Phys
