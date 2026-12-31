import Rank2.Forest.ExposureInteger
import Rank2.Forest.ExposureBoard
import Rank2.Internal.PlainMap
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sigma

/-! Polynomial tests on a bounded set of sites. Their definitions
over all commutative rings permit one integer compiler for every
field, including finite fields of small characteristic. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer
open scoped Classical Matrix

variable {m n d : ℕ} {R T : Type} [CommRing R] [CommRing T]
    {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m}
    {a : Left m R} {b : Right m R} {C : Mid m R}


def gate (a : Left m R) (C : Mid m R) (b : Right m R) (i j : Fin m) : Face R :=
  Matrix.fromBlocks (block C i j) (col b i) (row a j) 0

def remainder (a : Left m R) (C : Mid m R) (b : Right m R) (x r u t : Fin m) :=
  (gate a C b x r).det • gate a C b u t -
    gate a C b u r * (gate a C b x r).adjugate * gate a C b x t

def core (a : Left m R) (C : Mid m R) (b : Right m R) (x r u t : Fin m) : Mat2 R :=
  (remainder a C b x r u t).submatrix Sum.inl Sum.inl

set_option synthInstance.maxSize 4096
inductive Slot (m : ℕ) where
  | unit
  | left (i : Fin m) (p : Fin 2)
  | right (i : Fin m) (p : Fin 2)
  | edge (i j : Fin m)
  | mark (i j : Fin m) (p q : Plain.Ix)
  | pivot (i j : Fin m)
  | fault (x r u t : Fin m) (p q : Port)
  | enter (x r u t : Fin m) (p : Fin 2)
  | leave (x r u t : Fin m) (p : Fin 2)
  | minor (x r u t : Fin m)
  deriving Fintype

namespace Slot

def read (a : Left m R) (C : Mid m R) (b : Right m R) : Slot m → R
  | .unit => 1
  | .left i p => row a i () p
  | .right i p => col b i p ()
  | .edge i j => Plain.signal a C b i j
  | .mark i j p q => Plain.mark a C b i j p q
  | .pivot i j => (gate a C b i j).det
  | .fault x r u t p q => remainder a C b x r u t p q
  | .enter x r u t p => (core a C b x r u t * col b t) p ()
  | .leave x r u t p => (row a u * core a C b x r u t) () p
  | .minor x r u t => Plain.signal a C b u t * Plain.signal a C b x r -
      Plain.signal a C b u r * Plain.signal a C b x t

def weight : Slot m → ℕ
  | .unit => 0
  | .left .. | .right .. => 1
  | .edge .. | .pivot .. => 3
  | .fault .. => 4
  | .mark .. | .enter .. | .leave .. => 5
  | .minor .. => 6

end Slot
end Rank2.Expose

