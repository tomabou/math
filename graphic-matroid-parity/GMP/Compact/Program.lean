import GMP.Compact.Observer
import GMP.Flat.Mask

/-!
# Executable reduction and restoration

The wrapper accepts an arbitrary scalar program for the middle.
Its two end pieces are computed from the witnesses in Flat.
There is no selection of a procedure by classical choice here.
-/

namespace GMP.Compact

open Execution Shortcut

abbrev Routine (X Y : Type) := Code (ZMod 2) X Y

def pack : Routine GMP.Input Saved := Flat.planCompress.code
def gate : ScalarTerm (ZMod 2) Saved Bool := Flat.planNoSlots.term
def zeros : Routine Saved (Array ℕ) := Flat.planEmpty.code
def convert : Routine Answer (Array ℕ) := Flat.planImport.code
def lift : Routine (Array ℕ × Array ℕ) (Array ℕ) := Flat.planLift.code
def out : Routine (Array ℕ) Answer := Flat.planExport.code

def wrapper (p : GraphicCode) : GraphicCode :=
  .pipe (.pipe pack (.branch gate zeros
    (.pipe (.frame (.pipe p convert)) lift))) out

def observed (p : GraphicCode) : Body := fun x => erase (p.eval x)

theorem wrapper_spec (p : GraphicCode) (x : GMP.Input) :
    erase ((wrapper p).eval x) = outer (observed p) x := by
  let core : Flat.Plan (ZMod 2) (observed p) := ⟨p,fun _ => rfl⟩
  exact (Flat.Plan.pipe (Flat.planWrap (Flat.Plan.pipe core Flat.planImport))
    Flat.planExport).correct x

/-- The original label of each survivor is held through the inner call. -/
def back (ids : Array ℕ) (a : Answer) : Log Answer :=
  join (convert.eval a) fun bits => join (lift.eval (ids,bits)) out.eval

def blank (z : Saved) : Log Answer := join (zeros.eval z) out.eval

theorem run (p : GraphicCode) (x : GMP.Input) :
    (wrapper p).eval x = join (pack.eval x) (fun z =>
      choose (gate.eval z) (fun _ => blank z) (fun _ => join (p.eval z.2) (back z.1))) := by
  cases h : (gate.eval (pack.eval x).1).1 <;>
    simp only [wrapper,Code.eval,join,choose,carry,h,Bool.false_eq_true,ite_true,ite_false,
      blank,back,List.append_assoc,List.cons_append]

def algorithm (L : ℕ) (p : GraphicCode) : GraphicCode :=
  wrapper (Shortcut.compile (tests L) p)

def probe (L : ℕ) (x : GMP.Input) : Log Result :=
  join (pack.eval x) fun z => choose (gate.eval z)
    (fun _ => post (blank z) Sum.inl)
    (fun _ => suspend back z.1 (Shortcut.probe (tests L) z.2))

theorem execution (L : ℕ) (p : GraphicCode) (x : GMP.Input) :
    (algorithm L p).eval x = resume back p (probe L x) := by
  simp only [algorithm,run,probe,resume_join,resume_choose,resume_final,
    resume_suspend,Shortcut.execution]

theorem hit {L : ℕ} {x : GMP.Input} {z : Log Answer}
    (h : probe L x = (.inl z.1,z.2)) (p : GraphicCode) :
    (algorithm L p).Executes x z := by
  rw [Code.executes_iff,execution,h]
  rfl

end GMP.Compact
