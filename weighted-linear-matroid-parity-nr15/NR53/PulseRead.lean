import NR53.PulseSet

/-! Meaning of the sparse system. Only unmarked decreasing contacts are deferred to a global clock test. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pulse
open EchoCheck Wires
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}
open Stages Skew.Hubs.Echo
variable {b : Stage (Fin n)} {w : Mem (Bool × ℤ)} {f : Fin n → F}
variable {y : Drive F} {t a m : ℕ} {u : Mem F}
variable {A : (startHubs R y).Resolution} {v : Guide A} {q : Mem ℕ}

/-! Correctness of the provisional record, conditional only on the deferred zero test. If the old stage persists, even that test is automatic. -/
section

structure Reading (y : Drive F) (w : Motion) (l : Reply F) : Prop where
  cap : y.1.1.1.2 ≤ y.1.1.1.1
  speed : ∀ i < y.1.1.1.1, rateAt (rootMap y) i = (w i).2
  flag : ∀ i < y.1.1.1.1, wideAt (rootMap y) i = (w i).1
  mark : ∀ i < y.1.1.1.1, markAt (rootMap y) i = y.1.1.2.1 i
  fact : ∀ i < y.1.1.1.1, factorAt (rootMap y) i = (l i).2

variable (d : OnRoot R y) (s : Speeds w b) (r : Arrives b (startHubs R y)) (o : rising y w)
include d s r o

end

end NR53.Front.Pulse
