import NR53.PulseSet
import NR53.PulseRead
import NR53.TourCost

/-! Build the list and all the equations, run the checked sparse solver, and read out a proposal. The old table is never scanned in this program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pulse
section
open EchoCheck Wires

/-! A successful proposal reproduces all observed fields. The new physical cell is the explicit two-sided shear with its intra-part block cleared. -/
section
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}
open Stages Skew.Hubs.Echo
variable {b : Stage (Fin n)} {w : Mem (Bool × ℤ)} {f : Fin n → F}
variable {y : Drive F} {t a m : ℕ} {u : Mem F}
variable {A : (startHubs R y).Resolution} {v : Guide A} {q : Mem ℕ}
variable {l : Reply F}

section

def cell (x : Data F) (l : Reply F) (j i : ℕ) : F :=
  if x.2.1 j = x.2.1 i then 0 else
  entry x i j (l i).2 - (l j).2 * entry x i (x.2.1 j) (l i).2

namespace Reading
variable (h : Reading y w l)
include h

end Reading

end

/-! Each contact is stored by its distance from the end of the time horizon. These integer scores are unchanged by uniform motion. -/
section

def delay (y : Drive F) (w : Motion) (j i : ℕ) (a : F) :=
  if a = 0 then y.2.2.1 else
    allowedFor y.2.2.1 (y.1.2 i + y.1.2 j) ((w i).2 + (w j).2)

def score (y : Drive F) (w : Motion) (B : Grid F) (j i : ℕ) :=
  y.2.2.1 - delay y w j i (B j i)

def bent (y : Drive F) (w : Motion) (l : Reply F) := score y w (cell y.1.1 l)

namespace Reading
variable (h : Reading y w l) (d : OnRoot R y)
include h d

end Reading

end

/-! A strict upper bound on the corrected scores checks all deferred contacts and justifies reuse of the old zero-velocity grid. -/
section

def Below (y : Drive F) (w : Motion) (l : Reply F) :=
  ∀ j < y.1.1.1.2, ∀ i < y.1.1.1.1, bent y w l j i < y.2.2.1

variable (c : y.1.1.1.2 ≤ y.1.1.1.1) (p : Hollow y.1.1)
  (o : Below y w l)
include c p o

end

/-! The exact jump length is the minimum of the physical table bound and the linear scan for source contacts and individual branch limits. -/
section

namespace Reading
variable (h : Reading y w l) (d : OnRoot R y)
include h

end Reading

end

end

end

/-! A comparison of two computed scalar counters selects whether a sparse attempt is affordable. The comparison itself needs only a linear pass over axes. -/
section
open EchoCheck Wires
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : X → Data F} {w : X → Motion} {i j : X → ℕ} {z : X → MapData F}
variable {y : X → Drive F} {q : X → Mem ℕ} {p : X → Sites}

theorem log_linear (n : ℕ) : logFactor n ≤ n+1 :=
  Nat.le_of_lt_succ (Nat.log_lt_self _ (Nat.succ_ne_zero _))

end

end NR53.Front.Pulse
