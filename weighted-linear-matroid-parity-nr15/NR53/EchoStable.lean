import NR53.EchoPredict
import NR53.NextData
import NR53.EchoCharge
import NR53.Shape

/-! An untouched column of the physical table is identical, and any of its contacts having zero relative speed stays tight for the same time interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.EchoCheck
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}
open Stages Skew.Hubs.Echo
variable {b : Stage (Fin n)} {w : Mem (Bool × ℤ)} {f : Fin n → F}
variable {y : Drive F} {t a m : ℕ} {u : Mem F}
variable {l : Reply F} {q : Mem ℕ}

def Hollow (x : Data F) :=
  ∀ j < x.1.2, ∀ i < x.1.1, x.2.1 j = x.2.1 i → x.2.2.1 j i = 0

def rising (y : Drive F) (w : Motion) :=
  ∀ j < y.1.1.1.2, ∀ i < y.1.1.1.1, y.1.1.2.2.1 j i ≠ 0 →
    0 < (w i).2 + (w j).2 → 0 < y.1.2 i + y.1.2 j

namespace Reads
variable (h : Reads y w l) (p : Hollow y.1.1)
include h p

end Reads

end NR53.Front.EchoCheck
