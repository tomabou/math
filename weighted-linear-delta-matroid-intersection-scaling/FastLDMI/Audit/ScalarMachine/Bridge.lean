import FastLDMI.Audit.ScalarMachine.Parameters
import FastLDMI.Execution.Number.Dispatch
import FastLDMI.Global.Spiral.Factor
import FastLDMI.Audit.CallTree.Plan

/-!
# Links to the actual arithmetic callers

This covers calls through Dispatch, the reset command and plan, and the
numerical instructions embedded in Pulse for the spiral parameters.
-/

namespace FastLDMI.Audit.ScalarMachine

open Numeric Numeric.Machine Steps Steps.Evaluation

noncomputable section
variable {A B : Type} {f : A → B}

open Numeric.Dynamic.Doubling in
/-- A direct use of Prog.time in the retry loop records the zero test.
The result and six unit events are fixed by these instructions. -/
theorem retry_guard (g : ℕ) :
    runs (compile guardCode) g
      ⟨decide (g = 0),[.load,.literal,.store,.store,.jump,.compare]⟩ ∧
      guardCode.time g = 6 := by
  rw [prog_iff]
  exact ⟨rfl,rfl⟩

/-- No extra numeric operation is introduced by reading the two projections. -/
theorem dispatch (p : Prog f) (x : A) {r : Evaluation B}
    (h : runs (compile p) x r) :
    r.numberValue = Dispatch.eval p x := by
  rw [(prog_iff _ _ _).mp h, number_dispatch_eq]

theorem runNum_iff (p : Prog f) (q : Pulse A) (y : B) (t : ℕ) :
    Global.runNum p q y t ↔ ∃ e : List Event,
      runs (compile p) q.val ⟨y,e⟩ ∧ t = q.time+1+e.length := by
  constructor
  · rintro ⟨rfl,rfl⟩
    obtain ⟨v,c⟩ := Steps.prog_exact p q.val
    refine ⟨(runProg p q.val).events,(prog_iff _ _ _).mpr ?_,by rw [c]⟩
    exact obs_ext v.symm rfl
  · rintro ⟨e,h,rfl⟩
    obtain ⟨v,c,_⟩ := prog_exact p q.val h
    exact ⟨v,congrArg (q.time + 1 + ·) c⟩

theorem number_plan (p : Prog f) (q : Pulse A) (y : B) (l : List CallTree.Piece) :
    (CallTree.Plan.number p q).performs y l ↔
      ∃ r, runs (compile p) q.val r ∧ y = r.value ∧
        l = [.calc q,.step .jump] ++ r.events.map CallTree.Piece.step := by
  rw [CallTree.Plan.performs]
  simp only [prog_iff,exists_eq_left]

/-- The result passed to Pulse.invoke, including its entire cost field,
is recoverable from the erased numerical execution. -/
theorem execute_replacement (p : Prog f) (x : A) {r : Evaluation B}
    (h : runs (compile p) x r) :
    Global.Spiral.execute p x = Pulse.invoke ⟨r.value,r.events.length⟩ := by
  obtain ⟨v,c,_⟩ := prog_exact p x h
  rw [v,c]; rfl

def binary (a b : List Event) : List Event :=
  a ++ b ++ [.store,.store] ++ [.jump] ++ [.arithmetic]

private theorem add_log {g h : ℕ → ℕ} (a : Prog g) (b : Prog h) (x : ℕ) :
    (runProg (a.plus b) x).events =
      binary (runProg a x).events (runProg b x).events := rfl

private theorem mul_log {g h : ℕ → ℕ} (a : Prog g) (b : Prog h) (x : ℕ) :
    (runProg (a.times b) x).events =
      binary (runProg a x).events (runProg b x).events := rfl

/-- One base-256 step executes one literal and multiply, then a literal
and add. The value of the digit is present in the typed program. -/
private theorem push_log {g : ℕ → ℕ} (p : Prog g) (d : ℕ) (h : d ≤ 256) (x : ℕ) :
    (runProg (Global.Spiral.push p d h) x).events =
      binary (binary (runProg p x).events [.literal]) [.literal] := rfl

def coefficient : ℕ → List Event
  | 0 => [.literal]
  | k+1 => binary (binary (coefficient k) [.literal]) [.literal]

def formulaLog : List Event :=
  let a := binary (coefficient 8) (binary [.load] (coefficient 7))
  let b := binary (coefficient 8) (binary [.load] a)
  binary (coefficient 7) (binary [.load] b)

open Global.Spiral in
theorem formula_events (x : ℕ) :
    (runProg formula x).events = formulaLog := by
  unfold formula
  rw [cast_run]
  simp only [add_log,mul_log,coeff0,coeff1,coeff2,coeff3,push_log]
  rfl

private theorem binary_length (a b : List Event) :
    (binary a b).length = a.length+b.length+4 := by
  simp only [binary,List.length_append,List.length_cons,List.length_nil]

theorem coefficient_length (n : ℕ) : (coefficient n).length = 1 + 10*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coefficient,binary_length,binary_length,ih]
    simp only [List.length_cons,List.length_nil]
    omega

theorem formula_length : formulaLog.length = 331 := by
  simp only [formulaLog,binary_length,coefficient_length,List.length_cons,List.length_nil]

open Global.Spiral in
/-- The fixed polynomial in the setup has 331 unit events plus one call. -/
theorem formula_call (x : ℕ) :
    runs (compile formula) x ⟨(execute formula x).val,formulaLog⟩ ∧
      (execute formula x).time = 332 := by
  constructor
  · rw [prog_iff]
    exact obs_ext ((Steps.prog_exact formula x).1.symm) (formula_events x).symm
  · rw [(executed ..).2,← (Steps.prog_exact formula x).2,formula_events,formula_length]

end

end FastLDMI.Audit.ScalarMachine
