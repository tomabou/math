import FastLDMI.Gate.Recursive.Public
import FastLDMI.Gate.Command
import FastLDMI.Global.Concrete.Source

/-! # The sub-controller selected by the compiled strict size test -/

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
variable {N : ℕ} {x : Concrete.Hardware}

/-- The exact hardware and settings passed to the nested logger. -/
def selected (v : x.Valid) (r : Concrete.Prior x K N) (i : ℕ)
    (z : (Spiral.testSize N i).out = true) : Bank (rows i) i K :=
  let h := geometry i v.positive
  x.controller h (Spiral.prepare x.degree i).out
    (r (size i) (of_decide_eq_true z) _ _ _ _ h).1

def cost (x : Concrete.Hardware) (N i k : ℕ) :=
  (Spiral.testSize N i).ticks + (Spiral.prepare x.degree i).ticks + 1 + k

theorem invoke_iff (v : x.Valid) (r : Concrete.Prior x K N) :
    Concrete.invoke v r i j y t ↔
    ∃ (z : (Spiral.testSize N i).out = true) (k : ℕ), Raw.logger (selected v r i z) j y k ∧
      t = cost x N i k := by
  rw [Concrete.invoke]
  split
  next z =>
    constructor
    · rintro ⟨k,e,u⟩
      exact ⟨z,k,e,u⟩
    · rintro ⟨_,k,e,u⟩
      exact ⟨k,e,u⟩
  next h =>
    exact ⟨False.elim,fun ⟨z,_⟩ => h z⟩

/-- The proof of decrease is obtained from the actual branch of the compiled call.
Both initialization clocks and the jump are included outside the logger. -/
theorem invoked (v : x.Valid) (r : Concrete.Prior x K N)
    (src : Concrete.invoke v r i j y t) :
    ∃ (z : (Spiral.testSize N i).out = true) (f : Trace (selected v r i z)),
      size i < N ∧ steps (selected v r i z) j f ∧ f.answer = y ∧
      t = cost x N i f.time ∧
      ∀ B r' a w k, (Console.Activity.command B r' a w,k) ∈ billed f.tape →
        Global.execute (selected v r i z) B r' a w k := by
  obtain ⟨z,k,e,u⟩ := (invoke_iff v r).mp src
  obtain ⟨s,l,w⟩ := logger.mp e
  obtain ⟨f,g,b,h,_,_⟩ := realize w
  exact ⟨z,f,of_decide_eq_true z,g,b,by rw [h,u],charged f.tape⟩

theorem invoke_restricted (v : x.Valid) (r : Concrete.Prior x K N)
    {z : (Spiral.testSize N i).out = true} {k : ℕ}
    (sub : narrower q (selected v r i z)) (src : Raw.logger q j y k) :
    Concrete.invoke v r i j y (cost x N i k) ∧
    ∃ (g : Trace q) (f : Trace (selected v r i z)), steps q j g ∧
      steps (selected v r i z) j f ∧ g.answer = y ∧ g.time = k ∧ f.answer = y ∧ f.time = k ∧
      f.last = g.last ∧ billed f.tape = billed g.tape := by
  obtain ⟨h,w⟩ := paired (edit_eq sub.1) (execute_mono sub) src
  exact ⟨(invoke_iff v r).mpr ⟨z,k,h,rfl⟩,w⟩

theorem forced_batch (sub : narrower q p) (src : Raw.logger q j y t)
    (det : Numeric.Deterministic (Raw.machine p).op) {f : Trace p} (run : steps p j f) :
    ∀ B r w, Console.Activity.command B r .batch w ∈ route f →
      ∃ e, r.extra = some e ∧ Gate.accepted q r.digits (r.mem,e) := by
  intro B r w h
  obtain ⟨k,d⟩ := (forced sub.1 (execute_mono sub) src det run).2.2.2 B r .batch w h
  exact Gate.extract d

end
end FastLDMI.Gate.Recursive
