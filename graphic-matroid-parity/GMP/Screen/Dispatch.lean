import GMP.Screen.Scan
import GMP.Screen.Bound
import GMP.Solver.Main

/-!
# Executing the prefix of an arbitrary solver

The input array has one owner throughout the front end. On a miss
the unchanged input passes to the supplied procedure. On success
only the mask survives. The optional observation records all the
events of the composed program on that branch, including the final
assignment and guard.
-/

namespace GMP.Screen

open GMP.Execution

def front : P GMP.Input (Answer × Bool) := .pipe scan check

private def finish (p : GraphicCode) : P (Answer × Bool) (Array Bool) :=
  .branch (.value .bit (.snd .arg)) (.value (.comp .fst .snd))
    (.input (.comp .fst .fst) p)

def compile (p : GraphicCode) : GraphicCode := .pipe front (finish p)

/-- Record the entire trace if this branch terminates the algorithm. -/
def observe (a : Log (Answer × Bool)) : Option (Log (Array Bool)) :=
  if a.1.2 then some (a.1.1.2,a.2 ++ [.assign,.guard]) else none

/-- None means that the continuation is needed. -/
def probe (x : GMP.Input) := observe (front.eval x)

private theorem joined (p : GraphicCode) (a : Log (Answer × Bool)) :
    Execution.join a (finish p).eval =
      if a.1.2 then (a.1.1.2,a.2 ++ [.assign,.guard]) else
        let b := p.eval a.1.1.1
        (b.1, a.2 ++ .assign :: .guard :: b.2) := by
  rcases a with ⟨⟨z,b⟩,events⟩
  cases b <;> rfl

theorem execution (p : GraphicCode) (x : GMP.Input) :
    (compile p).eval x =
      let a := front.eval x
      if a.1.2 then (a.1.1.2,a.2 ++ [.assign,.guard]) else
        let b := p.eval a.1.1.1
        (b.1, a.2 ++ .assign :: .guard :: b.2) :=
  joined p (front.eval x)

private theorem recorded (p : GraphicCode) {a : Log (Answer × Bool)}
    {z : Log (Array Bool)} (h : observe a = some z) :
    Execution.join a (finish p).eval = z := by
  rcases a with ⟨⟨y,b⟩,es⟩
  cases b
  · exact False.elim (by simp [observe] at h)
  exact Option.some.inj h

theorem exact_run {x : GMP.Input} {z : Log (Array Bool)} (h : probe x = some z)
    (p : GraphicCode) : (compile p).eval x = z :=
  recorded p (a := front.eval x) h

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem front_spec :
    ∃ J : Finset (Fin m), G.Feasible J ∧
      (front.eval (GMP.encode G)).1 =
        ((GMP.encode G,GMP.mask J),full n m J.card) ∧
      (front.eval (GMP.encode G)).2.length + 2 ≤ overhead n m := by
  obtain ⟨J,hf,f,t⟩ := scan_spec G
  obtain ⟨cert,q⟩ := check_run (GMP.encode G) J
  refine ⟨J,hf,?_⟩
  change (run front (GMP.encode G)).1 = _ ∧ (run front (GMP.encode G)).2+2 ≤ _
  have hn : (GMP.encode G).1 = n := rfl
  rw [hn] at cert
  simp only [front,run_pipe,Cost.bind,f,cert,overhead]
  exact ⟨trivial,by omega⟩

theorem probe_correct {z : Log (Array Bool)} (h : probe (GMP.encode G) = some z) :
    z.1.size = m ∧ G.Maximum (decode m z.1) ∧ z.2.length ≤ overhead n m := by
  obtain ⟨J,hf,v,price⟩ := front_spec G
  simp only [probe,observe,v] at h
  split at h
  · rename_i hit
    obtain rfl := Option.some.inj h
    simp only [size_mask,decode_mask,List.length_append,List.length_cons,List.length_nil]
    exact ⟨trivial,optimum G hf hit,price⟩
  contradiction

end GMP.Screen
