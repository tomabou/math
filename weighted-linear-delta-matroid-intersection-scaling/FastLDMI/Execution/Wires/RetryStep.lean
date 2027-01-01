import FastLDMI.Execution.Wires.RetryStages

/-! # A completed answer determines the response, and every response comes from a completed answer -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

namespace Retry
open Subcalls.Trial
variable {w : Session A U V X} {d : Data (Fin n) I} {x : A} {q : Cap}
    {y : A} {g : ℕ} {l : Script (Demand.Arg A U V X)}

theorem request_exact {z : Session.Input A} {a : A × ℕ} :
    (request w).Fires z a l ↔ Demand.Answered w z a l := by
  rw [Line.Fires,request_run,Option.map_eq_some_iff]
  unfold Demand.Answered
  simp only [Prod.mk.injEq]
  apply exists_congr
  intro v
  exact and_congr_right fun _ => and_congr eq_comm eq_comm

theorem step_run :
    (step w d).run (x,q.root,q.odd) =
    ((request w).run (x,(header d q).value)).map fun v =>
      (((header d q).value,v.1),introTape d q ++ v.2) := by
  simp only [step,Line.run,bounds_run,Option.bind_eq_bind,Option.bind_some,pure]
  cases (request w).run (x,(header d q).value) <;> rfl

theorem step_exact (e : Demand.Answered w (x,(header d q).value) (y,g) l) :
    (step w d).Fires (x,q.root,q.odd) ((header d q).value,y,g) (introTape d q ++ l) := by
  rw [Line.Fires,step_run,show _ = _ from request_exact.mpr e]
  rfl

theorem step_invert {h : Response A} (e : (step w d).Fires (x,q.root,q.odd) h l) :
    ∃ y g t, Demand.Answered w (x,(header d q).value) (y,g) t ∧
      h = ((header d q).value,y,g) ∧ l = introTape d q ++ t := by
  rw [Line.Fires,step_run,Option.map_eq_some_iff] at e
  obtain ⟨⟨⟨y,g⟩,u⟩,h,r⟩ := e
  obtain ⟨a,b⟩ := Prod.mk.inj r
  exact ⟨y,g,u,request_exact.mp h,a.symm,b.symm⟩

end Retry

end
end FastLDMI.Wires
