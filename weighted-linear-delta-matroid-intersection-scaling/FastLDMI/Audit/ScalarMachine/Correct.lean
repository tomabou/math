import FastLDMI.Audit.ScalarMachine.Relation
import FastLDMI.Execution.Number.Correct

/-!
# Agreement on every numerical program and input

Erasing the specification and its bound leaves the complete event list
and value unchanged. The proof treats time as an observation of that list.
-/

namespace FastLDMI.Audit.ScalarMachine

open Numeric Numeric.Machine Steps Steps.Evaluation

variable {A B : Type} {k : ℕ} {f : A → B}

theorem erase_runs (p : Code k f) :
    runs (erase p) = fun x r => r = runNumber p x := by
  induction p with
  | atom a =>
    funext x r
    exact propext (atom_exact a x r)
  | pair _ _ u v =>
    funext x r
    simp only [erase,runs,runNumber,u,v,exists_eq_left,paired]
  | seq _ _ u v =>
    funext x r
    simp only [erase,runs,runNumber,u,v,exists_eq_left,compose]
  | bind _ _ u v =>
    funext x r
    simp only [erase,runs,runNumber,u,v,exists_eq_left,keep]
  | branch t a b z u v =>
    funext x r
    simp only [erase,runs,runNumber,z,u,v,exists_eq_left,Evaluation.cond]
    cases (runNumber t x).value <;> simp
  | option t a b z u v =>
    funext x r
    simp only [erase,runs,runNumber,z,u,v,exists_eq_left,Evaluation.option]
    cases (runNumber t x).value <;> simp
  | table m a u =>
    funext x r
    simp only [erase,runs,runNumber,u]
    exact propext (table_iff (fun i => runNumber a (x,i)) r)
  | mask m a u =>
    funext x r
    simp only [erase,runs,runNumber,u]
    exact propext (mask_iff (fun i => runNumber a (x,i)) r)
  | forward m a b u v =>
    funext x r
    simp only [erase,runs,runNumber,u,v]
    exact propext (ascend_iff (runNumber a x) (fun y i => runNumber b ((x,i),y)) r)
  | backward m a b u v =>
    funext x r
    simp only [erase,runs,runNumber,u,v]
    exact propext (descend_iff (runNumber a x) (fun i y => runNumber b ((x,i),y)) r)
  | tree _ _ _ _ _ _ _ _ a b c d e f g h =>
    funext x r
    simp only [erase,runs,runNumber,a,b,c,d,e,f,g,h,exists_eq_left,numberTree]

/-- A call to the concrete numeric interpreter is exactly a derivation of
the erased syntax, preserving the ordered events, not just their count. -/
theorem prog_iff (p : Prog f) (x : A) (r : Evaluation B) :
    runs (compile p) x r ↔ r = runProg p x := by
  rw [compile,erase_runs]
  rfl

theorem prog_total (p : Prog f) (x : A) :
    ∃! r, runs (compile p) x r :=
  ⟨runProg p x,(prog_iff p x _).mpr rfl,fun _ => (prog_iff p x _).mp⟩

theorem prog_exact (p : Prog f) (x : A) {r : Evaluation B}
    (h : runs (compile p) x r) :
    r.value = f x ∧ r.events.length = p.time x ∧ r.events.length ≤ p.bound := by
  rw [(prog_iff p x _).mp h]
  exact ⟨(Steps.prog_exact p x).1,(Steps.prog_exact p x).2,Steps.prog_bound p x⟩

theorem call_iff (p : Prog f) (x : A) (y : B) (t : ℕ) :
    p.code.run x y t ↔ ∃ e : List Event, runs (compile p) x ⟨y,e⟩ ∧ e.length = t := by
  rw [number_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,(prog_iff p x _).mpr rfl,rfl⟩
  · rintro ⟨e,h,w⟩
    change (runProg p x).Emits y t
    rw [← (prog_iff p x _).mp h]
    exact ⟨rfl,w⟩

theorem cast_run {g : A → B} (p : Prog f) (e : ∀ x, f x = g x) (x : A) :
    runProg (p.cast e) x = runProg p x := by
  rw [← prog_iff,← compile_cast p e]
  exact (prog_iff _ _ _).mpr rfl

end FastLDMI.Audit.ScalarMachine
