import Rank2.Generic
import Rank2.ShiftTables

/-! # Scalar transfers, restricted to one or two blocks

A block carries two coordinates and the *same* scalar variable on both.
All coefficients below are ordinary polynomial coefficients, including
when the characteristic is two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Rank2.Pencil Rank2.Transfer

abbrev Left (m : ℕ) (K : Type) := Matrix Unit (Line m) K
abbrev Right (m : ℕ) (K : Type) := Matrix (Line m) Unit K
abbrev Mid (m : ℕ) (K : Type) := Matrix (Line m) (Line m) K

variable {m : ℕ} {K : Type}

def row (a : Left m K) (i : Fin m) : Matrix Unit (Fin 2) K :=
  a.submatrix id (Prod.mk i)
def col (b : Right m K) (i : Fin m) : Matrix (Fin 2) Unit K :=
  b.submatrix (Prod.mk i) id
def block (C : Mid m K) (i j : Fin m) : Matrix (Fin 2) (Fin 2) K :=
  C.submatrix (Prod.mk i) (Prod.mk j)

@[simp] theorem row_apply (a : Left m K) (i : Fin m) (u : Unit) (v : Fin 2) :
    row a i u v = a u (i,v) := rfl
@[simp] theorem col_apply (b : Right m K) (i : Fin m) (u : Fin 2) (v : Unit) :
    col b i u v = b (i,u) v := rfl
@[simp] theorem block_apply (C : Mid m K) (i j : Fin m) (u v : Fin 2) :
    block C i j u v = C (i,u) (j,v) := rfl

variable [Field K] (a : Left m K) (C : Mid m K) (b : Right m K)

def direct (i : Fin m) : K := (row a i * col b i) () ()

def hit (i j : Fin m) : K := (row a i * block C i j * col b j) () ()

def triple (i j k : Fin m) : K :=
  (row a i * block C i j * block C j k * col b k) () ()

def quadruple (i j k l : Fin m) : K :=
  (row a i * block C i j * block C j k * block C k l * col b l) () ()

def mixed (i j : Fin m) : K := hit a C b i j + hit a C b j i

/-- Coefficient with exponents two at i and one at j. -/
def cubic (i j : Fin m) : K :=
  triple a C b i i j + triple a C b i j i + triple a C b j i i

/-- Coefficient with exponents two at i and two at j. -/
def quartic (i j : Fin m) : K :=
  quadruple a C b i i j j + quadruple a C b i j i j + quadruple a C b i j j i +
  quadruple a C b j i i j + quadruple a C b j i j i + quadruple a C b j j i i

structure Single (i : Fin m) : Prop where
  first : direct a b i = 0
  second : hit a C b i i = 0

structure Pair (i j : Fin m) : Prop where
  ij : mixed a C b i j = 0
  iij : cubic a C b i j = 0
  ijj : cubic a C b j i = 0
  iijj : quartic a C b i j = 0

structure Local (s : Support m) : Prop where
  single : ∀ i : Fin m, s i = true → Single a C b i
  pair : ∀ i j : Fin m, i ≠ j → s i = true → s j = true → Pair a C b i j

def Active (s : Support m) : Prop :=
  ∀ i : Fin m, s i = true → row a i ≠ 0 ∧ col b i ≠ 0

def Vanishes (s : Support m) (t : Fin m → K) : Prop :=
  (a.map (liftHom m K)) * res (C.map (liftHom m K)) (displacement s t) *
    (b.map (liftHom m K)) = 0

end Rank2.Internal
