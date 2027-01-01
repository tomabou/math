import FastLDMI.Gate.Recursive.Setup

/-! # Reachability of every genuine recursive search request -/

namespace FastLDMI.Gate.Recursive
open Numeric Numeric.Entry Global CallTree
open CallTree.Recursive (Trace Tape Event steps walk Datum block spine body frames
  chainLog chain_time solve_iff body_time wrap)
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 4700
set_option maxHeartbeats 620000
set_option linter.unusedSectionVars false


variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p q : Bank (rows i) i K} {j : Datum i K}
  {s : Raw.Bundle i K} {y : TS2.Recursive.Log i K} {t : ℕ}

open Envelope
variable {N : ℕ} {x : Concrete.Hardware}

def commandSafe (c : ServiceSteps.Setup (rows i) i K) (f : Trace (originalBank c)) :=
  ∀ B r w, Console.Activity.command B r .batch w ∈ route f →
    ∃ e, r.extra = some e ∧ legal c r.digits (r.mem,e)

theorem legal_batches {c : ServiceSteps.Setup (rows i) i K}
    (src : Raw.logger (guardedBank c) j y t)
    (det : Numeric.Deterministic (Raw.machine (originalBank c)).op)
    {f : Trace (originalBank c)} (run : steps (originalBank c) j f) :
    commandSafe c f := by
  intro B r w h
  obtain ⟨e,m,g⟩ := forced_batch (subbank c) src det run B r w h
  exact ⟨e,m,legal_request c g⟩

structure Checked (v : x.Valid) (N : ℕ) (j : Datum i K) (y : TS2.Recursive.Log i K)
    (t : ℕ) (f : Trace (originalBank (setup v K i))) : Prop where
  run : steps (originalBank (setup v K i)) j f
  result : f.answer = y
  ticks : t = cost x N i f.time
  history : TS2.Recursive.Logged j.1 j.2 (Spiral.pitch N) y
  pair : ∃ g : Trace (guardedBank (setup v K i)),
    steps (guardedBank (setup v K i)) j g ∧ g.answer = y ∧ g.time = f.time ∧
    f.last = g.last ∧ billed f.tape = billed g.tape
  clock : ∀ B r a w k, (Console.Activity.command B r a w,k) ∈ billed f.tape →
    Global.execute (guardedBank (setup v K i)) B r a w k
  searches : commandSafe (setup v K i) f

theorem inspect (v : x.Valid) (r : Concrete.Prior x K N) (ok : InputOK N j)
    (call : Concrete.invoke v r i j y t)
    {f : Trace (originalBank (setup v K i))} (run : steps (originalBank (setup v K i)) j f) :
    Checked v N j y t f := by
  obtain ⟨k,z,h,u⟩ := (prepared v r).mp call
  have a := original v K z.le
  have b := guarded v K z.le
  have sub := subbank (setup v K i)
  obtain ⟨src,l⟩ := recover sub b a ok h
  obtain ⟨out,d,p,c⟩ := forced_billed (edit_eq sub.1) (execute_mono sub) src a.fixed run
  exact ⟨run,out,by rw [d,u],l,by rw [d]; exact p,c,legal_batches src a.fixed run⟩

/-- A genuine call on the stated recursive domain decreases the public size.
Every trace of its smaller machine is protected, including the exact
charge of each command and the solve operands of each batch. -/
theorem invocation (v : x.Valid) (r : Concrete.Prior x K N) (ok : InputOK N j)
    (call : Concrete.invoke v r i j y t) :
    size i < N ∧ (∃ f, Checked v N j y t f) ∧
    ∀ f, steps (originalBank (setup v K i)) j f → Checked v N j y t f := by
  obtain ⟨k,z,h,_⟩ := (prepared v r).mp call
  obtain ⟨f,u,_,_⟩ := (logger_exact (original v K z.le).fixed).mp h
  exact ⟨z,⟨f,inspect v r ok call u⟩,fun _ => inspect v r ok call⟩

/-- Conversely, the invocation is available on its whole domain. -/
theorem available (v : x.Valid) (r : Concrete.Prior x K N) (ok : InputOK N j)
    (z : size i < N) :
    ∃ y t, Concrete.invoke v r i j y t ∧ ∃ f, Checked v N j y t f := by
  obtain ⟨y,k,e,_⟩ := (original v K z.le).terminates ok
  have h : Concrete.invoke v r i j y (cost x N i k) :=
    (prepared v r).mpr ⟨k,z,e,rfl⟩
  exact ⟨_,_,h,(invocation v r ok h).2.1⟩

end
end FastLDMI.Gate.Recursive
