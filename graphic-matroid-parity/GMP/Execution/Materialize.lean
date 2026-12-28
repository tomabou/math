import GMP.Execution.Stale
import GMP.Execution.Stores

/-!
# Replacing sparse operations by concrete code

These three routines use only tuple syntax, indices, Boolean flags,
branches, scalar reads and scalar writes. A history records both the
answer to every query and the entire ordered list of events. The
old contents of the reserved cells are universally quantified.
-/

namespace GMP.Execution.Table

open GMP.Cost GMP.Execution.Stale

variable (F : Type) [Field F] [DecidableEq F]

abbrev actual :=
  History (fun a i => (readCells F).eval (a,i))
    (fun a i v => (writeCells F).eval (a,i,v))

theorem actual_eq : actual F = Physical := by
  have rd : (fun a i => (readCells F).eval (a,i)) =
      (fun a : Backing => Table.get a.2) := by
    funext a i
    exact cellTerm_eval F a.2 i
  have wr : (fun a i v => (writeCells F).eval (a,i,v)) =
      (fun a i v => Table.edit (a,i,v)) := by
    funext a i v
    exact writeCells_eval F a i v
  unfold actual Physical
  rw [rd,wr]

/-- Reserve the range and execute an arbitrary sequence of reads and
writes. The scalar implementation preserves every answer and every
event, including the reservation itself and calls outside the range.
It also represents the final logical object. -/
theorem implement (base n : ℕ) (cells : Array ℕ) (space : cells.size = 3*n)
    {cs : List Call} {es : List Event} {last : Sparse}
    (h : Logical (Table.make n).1 cs es last) :
    let z := (header F).eval (base,n)
    z.1.1 = base + cells.size ∧ z.1.2.1 = base ∧ z.2 = (Table.make n).2 ∧
    ∃ b, actual F (z.1.2.2.1,z.1.2.2.2,cells) cs es b ∧ Sparse.Models last b := by
  rw [header_eval,actual_eq]
  exact ⟨congrArg (base + ·) space.symm,rfl,rfl,Stale.realize h space⟩

end GMP.Execution.Table
