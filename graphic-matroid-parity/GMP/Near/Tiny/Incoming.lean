import GMP.Near.Tiny.Repeat

/-!
# Assembling a request with two numerical copies

The caller supplies both raw-bit copy indices and one global
reference. A small list may contain rows of both raw bits,
so the raw-bit hint in the aggregate entry is ignored here.
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Shelf := Table × Short.Search × Directory
abbrev Incoming (E : Type) := Aggregate.Message E Short.Columns × Shelf
abbrev Page (E : Type) := Incoming E × ℕ × Filter
abbrev Round (E : Type) := Page E × Pair

variable {E : Type}

def owner (v : Incoming E) := v.1.2.1
def choice (v : Incoming E) := v.1.1.1.1
def ref (v : Incoming E) := (choice v).2
def columns (v : Incoming E) := v.1.1.1.2
def payload (v : Incoming E) := v.1.1.2

def place (v : Incoming E) : Site := ⟨v.2.1.1.1,v.2.2.1.1.2,owner v⟩

def ingredient (rev : Bool) (v : Incoming E) : MatrixInput :=
  ((v.2.1.1.1,v.2.2.1),owner v,rev,columns v)

def material (k : ℕ) (rev : Bool) (v : Incoming E) : Filter :=
  let data := v.2.2.2
  let i := owner v
  (word data i,matrix k (ingredient rev v),flags data i (choice v).1.1,
    flags data i (choice v).1.2)

def allowance (v : Incoming E) :=
  2*Short.extent v.2.2.1.1.2 (owner v)+2

def openPage (k : ℕ) (rev : Bool) (v : Incoming E) := (allowance v,material k rev v)

theorem matrixView (rev : Bool) (E : Type) : View Bit (ingredient (E := E) rev) := by
  unfold ingredient owner columns
  certify_cost

def materialFormula (k : ℕ) (rev : Bool) (E : Type) :
    Formula Bit (material (E := E) k rev) := by
  let m := Formula.focus (matrixView rev E) (matrixFormula k)
  unfold material
  exact m.save (e := fun z =>
    (word z.1.2.2.2 (owner z.1),z.2,
      flags z.1.2.2.2 (owner z.1) (choice z.1).1.1,
      flags z.1.2.2.2 (owner z.1) (choice z.1).1.2)) (by fixed_formula)

def pageFormula (k : ℕ) (rev : Bool) (E : Type) :
    Formula Bit (openPage (E := E) k rev) :=
  Formula.pair (f := allowance) (by fixed_formula) (materialFormula k rev E)

end GMP.Near.Tiny
