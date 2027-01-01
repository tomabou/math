import FastLDMI.Gate.Recursive.Invoke

/-! # A certified sub-controller both terminates and fixes the command durations -/

namespace FastLDMI.Gate.Recursive
open Numeric Numeric.Entry Global CallTree
open CallTree.Recursive (Trace Tape Event steps walk Datum block spine body frames
  chainLog chain_time solve_iff body_time wrap)
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false


variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p q : Bank (rows i) i K} {j : Datum i K}
  {s : Raw.Bundle i K} {y : TS2.Recursive.Log i K} {t : ℕ}

open Envelope
variable {N D : ℕ} {x : Concrete.Hardware}

structure Ready (p : Bank (rows i) i K) (N : ℕ) : Prop where
  fixed : Numeric.Deterministic (Raw.machine p).op
  bounded : ∃ price, TS2.Recursive.Logging (Raw.logger p) N (Spiral.pitch N) price

theorem certified {ε : ℝ} (a : Arithmetic ε) (d : 0 < D)
    {f : ScaleFees} {e : Equipment (rows i) i K}
    (w : Installed e f (label (rows i) i (parameters (size i) D).1
      (Global.chosen (positive i) d).bound.mpos) (size i) (parameters (size i) D).2.1)
    (z : size i ≤ N) :
    Ready (Concrete.clean
      (a.scheduled (geometry i d) D (Spiral.prepare D i).out e)) N := by
  obtain ⟨v,r⟩ := Arithmetic.control (positive i) d
  have h := geometry i d
  obtain ⟨_,b⟩ := a.cover h w v
  obtain ⟨_,l⟩ := Spiral.subcall_ok a d h w v r z
  constructor
  · rw [Concrete.machine_eq]
    change Numeric.Deterministic (Raw.machine (a.scheduled h D (parameters (size i) D) e)).op
    rw [a.schedule h d e]
    exact Raw.deterministic b
  · rw [Concrete.logger_eq]
    exact ⟨_,l⟩

open LDMI Numeric.Entry.Code

/-- These are the four semantic preconditions of the weighted recursive interface.
The strict public size check is a separate condition. -/
structure InputOK (N : ℕ) (j : Datum i K) : Prop where
  alt : Alt j.1
  isolated : First.isolated j.1
  unique : Logger.Unique j.1
  small : ∀ a, j.2 a ≤ N

theorem Ready.terminates (a : Ready p N) (b : InputOK N j) :
    ∃ y k, Raw.logger p j y k ∧ TS2.Recursive.Logged j.1 j.2 (Spiral.pitch N) y := by
  obtain ⟨_,l⟩ := a.bounded
  obtain ⟨y,⟨k,r,_⟩,g⟩ := l.run b.alt b.isolated b.unique j.2 b.small
  exact ⟨y,k,r,g⟩

/-- Whenever the ordinary logger was called on its stated domain, the
restricted logger also ran with precisely the same result and duration.
No acceptance test is used to choose the ordinary execution. -/
theorem recover (sub : narrower q p) (a : Ready q N) (b : Ready p N) (c : InputOK N j)
    (src : Raw.logger p j y t) :
    Raw.logger q j y t ∧ TS2.Recursive.Logged j.1 j.2 (Spiral.pitch N) y := by
  obtain ⟨y',t',u,l⟩ := a.terminates c
  have h := (paired (edit_eq sub.1) (execute_mono sub) u).1
  obtain ⟨_,hp⟩ := b.bounded
  obtain ⟨rfl,rfl⟩ := hp.det src h
  exact ⟨u,l⟩

end
end FastLDMI.Gate.Recursive
