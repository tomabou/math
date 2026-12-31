import NR53.BeginWire

/-! Join child sites and install their saved local block. -/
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
def install (T : Board F I E V) (C : Matrix I I F) :=
  { T with mat := T.mat + plug T.port C }

structure Legal (s p : I → ℤ) (C : Matrix I I F) : Prop where
  alt : Alt C
  price : ∀ i k, C i k ≠ 0 → 0 ≤ p i + p k ∧ s i + s k = 0

variable (h : T.Valid s w root a p M)
include h

end Board
end NR53.Phys
