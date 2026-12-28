import GMP.Panels.Schedule.Prepare

namespace GMP.Panels.Kernel

open GMP.Cost GMP.Reduction.ArrayCode GMP.Search GMP.Shell


open Commit Stack

variable {U S : Type} (b : Routine Bit (U × Pre) S)
  (p : Trial (Aux × S))

def invoke (z : U × Ready) : Run (Supply S) :=
  let out := frame b.run (z.2.1,z.1,z.2.2)
  (((out.1.2,out.1.1.1),out.1.1.2),out.2)

theorem invoke_checked : Checked Bit (invoke b) := by
  have mv : Move Bit (fun z : U × Ready => (z.2.1,z.1,z.2.2)) := by certify_cost
  have fin : Move Bit (fun z : (Assets × Draft) × S => ((z.2,z.1.1),z.1.2)) := by
    certify_cost
  exact Checked.output (.input mv (.frame b.checked)) fin

def execute (g : Feed → Run Ready) (b : Routine Bit (U × Pre) S)
    (p : Supply S → Run Answer) (z : U × Feed) : Run Answer :=
  Cost.bind (frame g z) fun v => Cost.bind (invoke b v) p

theorem execute_checked {g : Feed → Run Ready} {q : Supply S → Run Answer}
    (ok : Checked Bit g) (good : Checked Bit q) : Checked Bit (execute g b q) :=
  .pipe (.frame ok) (.pipe (invoke_checked b) good)

def compile : Routine Bit (U × Feed) Answer :=
  ⟨execute prepare b (run p),execute_checked b prepare_checked (checked p)⟩

theorem execute_eq {g : Feed → Run Ready} {q : Supply S → Run Answer}
    {u : U} {z : Feed} {v : Assets} {d : Draft} {e : Pre} {w : S}
    (first : (g z).1 = ((v,d),e)) (second : (b.run (u,e)).1 = w) :
    execute g b q (u,z) =
      ((q ((w,v),d)).1,(g z).2+((b.run (u,e)).2+(q ((w,v),d)).2+1)+1) := by
  simp only [execute,invoke,Cost.bind,frame,first,second]

end GMP.Panels.Kernel

