import GMP.Panels.Decoder.Form

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}


def Active (tree : Fin p → Bool) (v : Fin (p+1)) :=
  v = 0 ∨ ∃ i, tree i = true ∧ v = i.succ

/-- A contracted tree and the retained chords. Root loops occupy
the unused slots, so both edge lists have the same index type. -/
structure Fragment (p : ℕ) where
  tree : Fin p → Bool
  T : Graph (p+1) p
  D : Graph (p+1) p
  atlas : Fin (p+1) → Fin p → Bit
  dropT : ∀ i, tree i = false → (T i).1 = (T i).2
  dropD : ∀ i, tree i = true → (D i).1 = (D i).2
  verticesT : ∀ i, Active tree (T i).1 ∧ Active tree (T i).2
  verticesD : ∀ i, Active tree (D i).1 ∧ Active tree (D i).2
  connected : ∀ a, (∀ i, grad T a i = 0) → ∀ v, Active tree v → a v = a 0
  root : ∀ i, atlas 0 i = 0
  zero : ∀ i, tree i = false → ∀ v, atlas v i = 0
  unit : ∀ i j, grad T (fun v => atlas v i) j = if tree j then one i j else 0

namespace Fragment

variable (P : Fragment p)

def base (u : Fin p → Bit) (x : Fin p) := if P.tree x then u x else 0
def chord (u : Fin p → Bit) (x : Fin p) := if P.tree x then 0 else u x

def potential (u : Fin p → Bit) (v : Fin (p+1)) := ∑ i, P.atlas v i * u i

def F (x y : Fin p) := grad P.D (fun v => P.atlas v x) y
def K (x y : Fin p) := P.F x y + P.F y x

def cross (u : Fin p → Bit) (x : Fin p) := ∑ y, P.F x y * u y
def entry (u : Fin p → Bit) (x : Fin p) := ∑ y, P.K x y * u y

def Sol (f : Fin p → Bit) (c : Bit) (u : Fin p → Bit) :=
  ∀ i, P.entry u i = c * f i

def Kernel (u : Fin p → Bit) := ∀ i, P.entry u i = 0

end Fragment

end GMP.Panels.Decoder

