import GMP.Adaptive.Test
import GMP.Adaptive.Tail

/-!
# One fixed scalar program for an unbounded cutoff

The test can inspect the original vertex count and the length of the
saved label array. The two bodies use the identical compressed graph.
Only a successful volume test enables unrestricted enumeration here.
The observer exposes precisely the prefix through the last attempted
test, including recovery if that test succeeds.
-/

namespace GMP.Adaptive

open Execution Compact

abbrev Checks := List Shortcut.Check

def prepare : Routine GMP.Input Context :=
  .input (.comp (.save .index (.fst .arg)) .swap) (.frame pack)

def finish (fs : Checks) (p : GraphicCode) : Routine Saved Shortcut.Answer :=
  .pipe (.branch gate zeros
    (.pipe (.frame (.pipe (Shortcut.compile fs p) convert)) lift)) out

def algorithm (L : ℕ) (p : GraphicCode) : GraphicCode :=
  .pipe prepare <| .pipe (test L) <|
    .branch (.value .bit (.snd .arg))
      (.input .fst (finish allTests p))
      (.input .fst (finish (Shortcut.tests L) p))

def inspect (fs : Checks) (s : Saved) : Log Result :=
  choose (gate.eval s) (fun _ => post (blank s) Sum.inl)
    (fun _ => suspend back s.1 (Shortcut.probe fs s.2))

def probe (L : ℕ) (x : GMP.Input) : Log Result :=
  join (prepare.eval x) fun u => join ((test L).eval u) fun z =>
    choose (pureVal z.2)
      (fun _ => inspect allTests z.1)
      (fun _ => inspect (Shortcut.tests L) z.1)

theorem finish_eq (fs : Checks) (p : GraphicCode) (s : Saved) :
    (finish fs p).eval s =
      choose (gate.eval s) (fun _ => blank s)
       (fun _ => join ((Shortcut.compile fs p).eval s.2) (back s.1)) := by
  cases h : (gate.eval s).1 <;>
    simp only [finish,Code.eval,join,choose,carry,h,Bool.false_eq_true,ite_true,ite_false,
      blank,back,List.append_assoc,List.cons_append]

theorem resume_finish (fs : Checks) (p : GraphicCode) (s : Saved) :
    resume back p (inspect fs s) = (finish fs p).eval s := by
  rw [finish_eq,inspect,resume_choose]
  simp only [resume_final,resume_suspend,Shortcut.execution]

theorem execution (L : ℕ) (p : GraphicCode) (x : GMP.Input) :
    (algorithm L p).eval x = resume back p (probe L x) := by
  rw [algorithm,Code.eval,probe,resume_join]
  congr 1
  funext u
  rw [Code.eval,resume_join]
  congr 1
  funext z
  rw [Code.eval,resume_choose]
  simp only [resume_finish,ScalarTerm.eval,ReadView.run,Code.eval,Transfer.run]

theorem hit {L : ℕ} {x : GMP.Input} {z : Log Shortcut.Answer}
    (yes : probe L x = (.inl z.1,z.2)) (p : GraphicCode) :
    (algorithm L p).Executes x z := by
  rw [Code.executes_iff,execution,yes]
  rfl

end GMP.Adaptive
