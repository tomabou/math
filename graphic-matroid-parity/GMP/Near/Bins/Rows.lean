import GMP.Near.Bins.Build
import GMP.Near.Fixed.Compile
import GMP.Near.Cascade.Inverse
import GMP.Near.Prefix

/-!
# Data for ordinary membership lists

Each registration carries an owner (vertex), a row number, and
four coordinate ranks. The ranks need not be distinct. The main
parameters are the number of owner slots, a rank bound, and the
number of parts allowed on one axis.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Row := ℕ × ℕ × Radix.Key
abbrev File := (ℕ × ℕ × ℕ) × Array Row
abbrev Chart := Array ℕ × Array ℕ
abbrev Axes := Chart × Chart × Chart × Chart

def owners (s : File) := s.1.1
def range (s : File) := s.1.2.1
def parts (s : File) := s.1.2.2
def entries (s : File) := s.2.size
def size (s : File) := entries s+owners s+range s

def record (s : File) (i : ℕ) := s.2[i]?.getD (0,0,0,0,0,0)
def owner (s : File) (i : ℕ) := (record s i).1
def row (s : File) (i : ℕ) := (record s i).2.1

def axis {A : Type} (a : A × A × A × A) (t : ℕ) :=
  if t = 0 then a.1 else if t = 1 then a.2.1 else if t = 2 then a.2.2.1 else a.2.2.2

def value (s : File) (t i : ℕ) := axis (record s i).2.2 t

def key (t : ℕ) (z : File × ℕ) : Radix.Key :=
  (owner z.1 z.2,value z.1 t z.2,0,0)

def radius (s : File) := owners s+range s

structure Good (s : File) : Prop where
  parts : 0 < Bins.parts s
  fit : Fits (entries s) (owners s) (owner s)
  values : ∀ t < 4, ∀ i < entries s, value s t i < range s

structure Ranked (s : File) (t : ℕ) (a : Chart) : Prop where
  sort : Radix.Sorted (entries s) (fun i => key t (s,i)) a.1
  inv : Cascade.Inverse a.1 a.2

def All (s : File) (a : Axes) := ∀ t < 4, Ranked s t (axis a t)

def lengthFormula : Formula Bit entries := by fixed_formula
def ownerFormula : Formula Bit owners := by fixed_formula
def radiusFormula : Formula Bit radius := by fixed_formula
def nodeFormula : Formula Bit (fun z : File × ℕ => owner z.1 z.2) := by fixed_formula
def keyFormula (t : ℕ) : Formula Bit (key t) := by fixed_formula

variable {s : File} {t i : ℕ}

theorem Good.keys (h : Good s) (ht : t < 4) (hi : i < entries s) :
    Radix.Fits (radius s) (key t (s,i)) := by
  have := h.fit i hi
  have := h.values t ht i hi
  simp only [Radix.Fits,radius,key]
  omega

def offsets (s : File) : Run (Array ℕ) :=
  let y := directory lengthFormula ownerFormula nodeFormula s
  (y.1.1,y.2)

theorem checkedOffsets : Checked Bit (fun s => keep s (offsets s)) :=
  checkedTrim (checkedDirectory lengthFormula ownerFormula nodeFormula) .fst

theorem offsets_spec : ∃ C, ∀ s, Good s →
    Index (entries s) (owners s) (owner s) (offsets s).1 ∧
    (offsets s).2 ≤ C*(size s+1) := by
  obtain ⟨C,h⟩ := directory_spec lengthFormula ownerFormula nodeFormula
  refine ⟨C,?_⟩
  intro s hs
  obtain ⟨ok,cost⟩ := h s hs.fit
  exact ⟨ok.index,cost.trans (Nat.mul_le_mul_left C (by unfold size; omega))⟩

end GMP.Near.Bins
