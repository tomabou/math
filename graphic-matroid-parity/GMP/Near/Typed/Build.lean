import GMP.Near.Typed.Address
import GMP.Near.Fixed.Tables

/-!
# Lowering the typed graph to binary adjacency tables

A chain of fixed length exposes the four possible structural ports
and their point types. The two small-list tags have no outgoing edge.
Only the first slot of a chain receives registrations or queries.
-/

namespace GMP.Near.Typed

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Route GMP.Near.Sample GMP.Near.Virtual
open GMP.Reduction.ArrayCode

abbrev Arrays := Array Token × Array Bool

def assemble (a : Arrays) (l : Tape) : Graph := (a.1,a.2,l)

def entries (m : Mode) := capacity m.2+1

def unpacked (p : Token) := decode p.1 p.2

def indexOf (y : ℕ × Vertex × ℕ) := position y.1 y.2.1 y.2.2

def flagAt (y : Mode × ℕ) :=
  let z := unpacked (y.1.2.D,y.2)
  decide (32 ≤ z.1.2.1)

def linksAt (y : Mode × ℕ) : Token :=
  let D := y.1.2.D
  let i := y.2
  if i = 0 then (0,0) else
  let z := unpacked (D,i)
  if 32 ≤ z.1.2.1 then (0,0) else
  let hop := transit (y.1,z)
  (if z.2 < 127 then i+1 else 0,if hop.2 then indexOf (D,hop.1,0) else 0)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

def sizeFormula : Formula F entries := by fixed_formula
def unpackFormula : Formula F unpacked := decodeFormula
def indexFormula : Formula F indexOf := posFormula
def flagFormula : Formula F flagAt := by fixed_formula [unpackFormula (F := F)]
def linksFormula : Formula F linksAt := by
  fixed_formula [unpackFormula (F := F),transitFormula (F := F),indexFormula (F := F)]

def build (F : Type) [Field F] [DecidableEq F] :=
  Fixed.both (table (sizeFormula (F := F)) linksFormula (0,0)) (table (sizeFormula (F := F)) flagFormula false)

theorem checkedBuild : Checked F (fun x => keep x (build F x)) :=
  checkedBoth (f := table (sizeFormula (F := F)) linksFormula (0,0))
    (g := table (sizeFormula (F := F)) flagFormula false) (checkedTable (sizeFormula (F := F)) linksFormula (0,0)) (checkedTable (sizeFormula (F := F)) flagFormula false)

end Syntax

def Built (m : Mode) (a : Arrays) :=
  Exact (entries m) (fun i => linksAt (m,i)) a.1 ∧
  Exact (entries m) (fun i => flagAt (m,i)) a.2

theorem build_spec (F : Type) [Field F] [DecidableEq F] :
    ∃ C : ℕ, ∀ m, let y := build F m
      Built m y.1 ∧ y.2 ≤ C*(entries m+1) :=
  both_spec (f := table (sizeFormula (F := F)) linksFormula (0,0))
    (g := table (sizeFormula (F := F)) flagFormula false) (P := fun m => Exact (entries m) (fun i => linksAt (m,i)))
    (Q := fun m => Exact (entries m) (fun i => flagAt (m,i))) (n := entries)
    (table_spec (sizeFormula (F := F)) linksFormula (0,0))
    (table_spec (sizeFormula (F := F)) flagFormula false)

structure Model (f : Bool) (x : Frame) (g : Graph) : Prop where
  size : g.1.size = capacity x+1
  flags : g.2.1.size = g.1.size
  adjacency : ∀ i ≤ capacity x, children g i = linksAt ((f,x),i)
  flag : ∀ i ≤ capacity x, small g i = flagAt ((f,x),i)

variable {f : Bool} {x : Frame} {a : Arrays} {u : Vertex} {g : Graph} {i j : ℕ}

theorem Built.model (h : Built (f,x) a) (l : Tape) : Model f x (assemble a l) := by
  refine ⟨h.1.size,h.2.size.trans h.1.size.symm,?_,?_⟩
  · intro i hi
    rw [children,assemble]
    simp only [h.1.cell i (Nat.lt_succ_of_le hi),Option.getD_some]
  intro i hi
  rw [small,assemble]
  simp only [h.2.cell i (Nat.lt_succ_of_le hi),Option.getD_some]

theorem Model.count_eq (h : Model f x g) : Near.count g = capacity x := by rw [Near.count,h.size,Nat.add_sub_cancel]

theorem Model.null (h : Model f x g) : children g 0 = (0,0) := h.adjacency _ (Nat.zero_le _)

theorem Model.flag_eq (h : Model f x g) (fit : Fits x u) (lt : j < 128) :
    small g (position x.D u j) = decide (32 ≤ u.2.1) := by
  rw [h.flag _ (fit.valid lt).2]
  simp only [flagAt,unpacked,fit.decode lt]

def pair (f : Bool) (x : Frame) (u : Vertex) (j : ℕ) : Token :=
  if 32 ≤ u.2.1 then (0,0) else
  let hop := transit ((f,x),u,j)
  (if j < 127 then position x.D u (j+1) else 0,if hop.2 then root x hop.1 else 0)

theorem Model.pair_eq (h : Model f x g) (fit : Fits x u) (lt : j < 128) :
    children g (position x.D u j) = pair f x u j := by
  have valid := fit.valid lt
  rw [h.adjacency _ valid.2]
  simp only [linksAt,unpacked,ite_eq_right (Nat.ne_of_gt valid.1),fit.decode lt,pair,indexOf,root]
  rfl

end GMP.Near.Typed
