import GMP.Execution.Backing
import GMP.Execution.Direct
import GMP.Execution.Steps

/-!
# Rules for using sparse storage

These three relations use the finite code for the header and physical
accesses. The premises contain no quoted cost and no prescribed event
list. A read must give precisely the value and events of the concrete
code on every backing store. A write must give the resulting logical
state and precisely the concrete events. The representation lemmas
ensure that every logical state has at least one backing store and that
a store represents at most one logical state.

The universal quantifiers in these rules check implementation
independence. A call executes once on the store that the caller owns.
-/

namespace GMP.Execution.Physical

open GMP.Cost (Sparse Backing)

variable (F : Type) [Field F] [DecidableEq F]

def reserve (n : ℕ) : Run Sparse := fun z =>
  Direct.code (Table.header F) = true ∧
    ∀ (base : ℕ) (cells : Array ℕ), cells.size = 3*n →
      let u := (Table.header F).eval (base,n)
      u.1.1 = base + cells.size ∧ u.1.2.1 = base ∧
        Sparse.Models z.1 (u.1.2.2.1,u.1.2.2.2,cells) ∧ u.2 = z.2

def read (x : Sparse × ℕ) : Run ℕ := fun z =>
  Direct.term (Table.readCells F) = true ∧
    ∀ a : Backing, Sparse.Models x.1 a → (Table.readCells F).eval (a,x.2) = z

def write (x : Sparse × ℕ × ℕ) : Run Sparse := fun z =>
  Direct.code (Table.writeCells F) = true ∧
    ∀ a : Backing, Sparse.Models x.1 a →
      let u := (Table.writeCells F).eval (a,x.2)
      Sparse.Models z.1 u.1 ∧ u.2 = z.2

theorem reserve_only (n : ℕ) : reserve F n = only (Table.make n) := by
  funext z
  apply propext
  constructor
  · rintro ⟨_,ok⟩
    let a : Array ℕ := Array.replicate (3*n) 0
    have ha : a.size = 3*n := Array.size_replicate
    obtain ⟨_,_,result,events⟩ := ok 0 a ha
    exact Prod.ext ((Table.realizes_make n a ha).unique result) events
  intro hz
  change Table.make n = z at hz
  subst z
  refine ⟨(Direct.routines F).1,?_⟩
  intro base cells space
  rw [Table.header_eval]
  exact ⟨congrArg (base + ·) space.symm,rfl,Table.realizes_make n cells space,rfl⟩

theorem read_only (x : Sparse × ℕ) : read F x = only (Table.read x) := by
  obtain ⟨s,i⟩ := x
  funext z
  apply propext
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨a,ha⟩ := s.representable
    exact (Table.readCells_eval F ha i).symm.trans (ok a ha)
  intro hz
  exact ⟨(Direct.routines F).2.1,fun _ h => (Table.readCells_eval F h i).trans hz⟩

theorem write_only (x : Sparse × ℕ × ℕ) : write F x = only (Table.write x) := by
  obtain ⟨s,i,v⟩ := x
  funext z
  apply propext
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨a,ha⟩ := s.representable
    obtain ⟨result,events⟩ := ok a ha
    obtain ⟨same,order⟩ := Table.writeCells_realizes F ha i v
    exact Prod.ext (same.unique result) (order.symm.trans events)
  intro hz
  change Table.write (s,i,v) = z at hz
  subst z
  exact ⟨(Direct.routines F).2.2,fun _ h => Table.writeCells_realizes F h i v⟩

end GMP.Execution.Physical

