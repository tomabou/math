import GMP.Tour.History.Memory
import GMP.Execution.Scalar
import Mathlib.Algebra.Field.ZMod

/-!
# The exact cost of borrowing a historical tour directory

An atlas consists of two owned arrays of triples. Temporarily removing
one entry of the historical directory exposes these arrays without a
copy. This file writes the routine in scalar syntax, identifies its
record evaluation with History.borrow and counts both exchanges.
-/

namespace GMP.Audit.Borrow

open GMP.Tour GMP.Tour.History GMP.Execution GMP.Execution.ScalarTrace

abbrev K := ZMod 2
abbrev Args := Store × Atlas
abbrev Reader (Y : Type) := Code K Args (Args × Y)

def tileFormat : Format K true Tile := .pair .index (.pair .index .index)

def atlasFormat : Format K true Atlas := .pair (.table tileCell) (.table tileCell)

def vacant : Code K Unit Atlas :=
  .pipe (.fresh tileFormat) (.invoke .unit (.lit .unit ()) (.fresh tileFormat) (.value .arg))

def remove : Code K (ℕ × Store) Args :=
  .invoke .unit (.lit .unit ()) vacant (.input .assoc (.exchange atlasFormat))

def put : Code K (ℕ × Args) Store := .pipe (.exchange atlasFormat) (.value .fst)

variable {Y : Type}

/-- Keep the index, open the slot, use the atlas and put it back. -/
def inspect (p : Reader Y) : Code K (ℕ × Store) (Store × Y) :=
  .input (.comp (.split (.save .index .arg) .arg) .assoc)
    (.pipe (.frame remove) (.pipe (.frame p)
      (.input (.comp .unassoc .swap) (.pipe (.frame put) (.value .swap)))))

private theorem pure_erase {X : Type} (x : X) :
    erase (pureVal x) = Cost.ret x := rfl

theorem record (p : Reader Y) (f : Store → Atlas → Cost.Run Y)
    (h : ∀ z, p.base.measured z = ((z,(f z.1 z.2).1),(f z.1 z.2).2))
    (a : Store) (i : ℕ) :
    let b := borrow a i f
    (inspect p).base.measured (i,a) = ((a,b.1),b.2) := by
  have first (z) : remove.base.measured z = openSlot z := by
    simp only [remove,vacant,Code.base,Procedure.measured,Procedure.eval,
      erase_join,fresh_eq,exchange_eq,Transfer.run,ReadView.run,pure_erase]
    rfl
  have last (z) : put.base.measured z = closeSlot z := by
    simp only [put,Code.base,Procedure.measured,Procedure.eval,erase_join,exchange_eq,
      Transfer.run,pure_erase]
    rfl
  unfold Procedure.measured at first last h
  simp only [inspect,Code.base,Procedure.measured,Procedure.eval,erase_join,erase_carry,
    Transfer.run,ReadView.run,Cost.frame,Cost.bind,first,last,h,borrow,restore,
    Cost.ret,pure_erase]

private theorem swap_count (z : ℕ × Args) :
    let u := ScalarTrace.replace atlasFormat z
    u.1 = (Cost.exchangeCell z).1 ∧ u.2.length = if z.1 < z.2.1.size then 7 else 3 := by
  by_cases h : z.1 < z.2.1.size
  · simp only [ScalarTrace.replace,Cost.exchangeCell,dite_eq_left h,ite_eq_left h]
    exact ⟨rfl,rfl⟩
  simp only [ScalarTrace.replace,Cost.exchangeCell,dite_eq_right h,ite_eq_right h]
  exact ⟨trivial,rfl⟩

private theorem first_count (i : ℕ) (a : Store) :
    let z := remove.eval (i,a)
    z.1 = (openSlot (i,a)).1 ∧ z.2.length = if i < a.size then 16 else 12 := by
  obtain ⟨eq,len⟩ := swap_count (i,a,History.empty)
  refine ⟨eq,?_⟩
  change (ScalarTrace.replace atlasFormat (i,a,History.empty)).2.length + 9 = _
  rw [len]
  split <;> rfl

private theorem last_count (i : ℕ) (z : Args) :
    let u := put.eval (i,z)
    u.1 = (closeSlot (i,z)).1 ∧ u.2.length = if i < z.1.size then 8 else 4 := by
  obtain ⟨eq,len⟩ := swap_count (i,z)
  refine ⟨congrArg Prod.fst eq,?_⟩
  change ((ScalarTrace.replace atlasFormat (i,z)).2 ++ [Event.assign]).length = _
  rw [List.length_append,len]
  split <;> rfl

/-- Even on an invalid index, the enclosing operation returns the same
store. Its overhead depends on validity alone. -/
theorem scalar (p : Reader Y) (h : ∀ z, (p.eval z).1.1 = z)
    (a : Store) (i : ℕ) :
    let b := p.eval (openSlot (i,a)).1
    let z := (inspect p).eval (i,a)
    z.1 = (a,b.1.2) ∧ z.2.length = b.2.length + if i < a.size then 27 else 19 := by
  have len : (openSlot (i,a)).1.1.size = a.size := by
    by_cases hi : i < a.size
    · rw [open_eq a i hi]
      exact Array.size_setIfInBounds ..
    simp only [openSlot,Cost.bind,Cost.exchangeCell,dite_eq_right hi]
  obtain ⟨r,c⟩ := first_count i a
  obtain ⟨s,d⟩ := last_count i (openSlot (i,a)).1
  rw [len] at d
  rw [restore] at s
  simp only [inspect,Code.eval,Transfer.run,ReadView.run,join,carry,pureVal,
    r,h,s,List.length_append,List.length_cons,List.length_nil,c,d]
  exact ⟨trivial,by split <;> omega⟩

end GMP.Audit.Borrow
