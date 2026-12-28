import GMP.Screen.Count
import GMP.Solver.Main

/-!
# Executing a finite sequence of optional stopping tests

Each test receives the original graph, returning the retained graph,
a mask and a flag. Compilation unrolls the given fixed list at the
level of syntax. No list of programs is given to the algorithm.

An observer executes exactly the tests it needs. The left answer
includes the entire trace of the compiled solver. On the right the
result contains the input to the continuation and the trace prefix.
Neither the sum type nor the observer is an instruction.
-/

namespace GMP.Shortcut

open GMP.Execution

abbrev Check := Screen.P GMP.Input (Screen.Answer × Bool)
abbrev Answer := Array Bool
abbrev Outcome := Answer ⊕ GMP.Input

def compile : List Check → GraphicCode → GraphicCode
  | [], p => p
  | f :: fs, p => .pipe f <|
      .branch (.value .bit (.snd .arg)) (.value (.comp .fst .snd))
        (.input (.comp .fst .fst) (compile fs p))

def probe : List Check → GMP.Input → Log Outcome
  | [], x => (.inr x,[])
  | f :: fs, x =>
    let a := f.eval x
    let events := a.2 ++ [.assign,.guard]
    if a.1.2 then (.inl a.1.1.2,events)
    else
      let b := probe fs a.1.1.1
      (b.1,events ++ b.2)

def finish (p : GraphicCode) (r : Log Outcome) : Log Answer :=
  match r.1 with
  | .inl y => (y,r.2)
  | .inr x =>
    let z := p.eval x
    (z.1,r.2 ++ z.2)

theorem execution (fs : List Check) (p : GraphicCode) (x : GMP.Input) :
    (compile fs p).eval x = finish p (probe fs x) := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih =>
    rw [compile,Code.eval,probe]
    generalize f.eval x = a
    rcases a with ⟨⟨⟨y,m⟩,b⟩,es⟩
    cases b
    · simp only [Code.eval,ScalarTerm.eval,Transfer.run,ReadView.run,join,choose,pureVal,
        Bool.false_eq_true,ite_false,ih]
      generalize probe fs y = z
      rcases z with ⟨_ | _,zs⟩ <;> simp [finish]
    rfl

/-- A successful inspection gives the same mask and every operation
of the solver, independently of which continuation was supplied. -/
theorem hit {fs : List Check} {x : GMP.Input} {a : Answer} {es : List Event}
    (h : probe fs x = (.inl a,es)) (p : GraphicCode) :
    (compile fs p).Executes x (a,es) := by
  rw [Code.executes_iff,execution,h]
  rfl

theorem miss {fs : List Check} {x y : GMP.Input} {es : List Event}
    (h : probe fs x = (.inr y,es)) (p : GraphicCode) :
    (compile fs p).Executes x ((p.eval y).1,es ++ (p.eval y).2) := by
  rw [Code.executes_iff,execution,h]
  rfl

end GMP.Shortcut
