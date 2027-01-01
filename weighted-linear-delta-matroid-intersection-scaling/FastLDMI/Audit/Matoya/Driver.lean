import FastLDMI.Audit.Matoya.Delivery
import FastLDMI.Audit.Whole.Equivalence

/-! # Executing the actual two splices

The arguments at both ends, and the costs passed to the digit code,
all have integer weight slots. `one` is itself a charged local result.
The computational call `execute` takes exactly the integer argument
from the preparation report, with no extraction or conversion pass.
All rational expressions below are denotations in typing judgements.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open Reduction Reduction.Physical
set_option maxRecDepth 3700
variable {n x y W : ℕ}

open Envelope Scaling.DigitSteps
noncomputable section
variable [Field K] [DecidableEq K] {J : IntegerInput n x y K} {z : K → Bool}
variable {v : Backend n x y K}

structure Bundle (v : Backend n x y K) where
  saved : Report K (Saved n x y K)
  one : Local (ℤ × ProblemZ n x y K)
  input : Report K (Payload n x y K)
  mask : Bits n x y
  digits : Log (calls v)
  choice : Report K (Selection n x y)
  output : Report K (LDMI.Result n x y)

def unit (p : ProblemZ n x y K) := eval (Reduction.Signed.one _) p

structure Driver (z : K → Bool) (v : Backend n x y K) (J : IntegerInput n x y K)
    (r : Bundle v) : Prop where
  first : Run ⟨n,x,y⟩ z (front K n x y) (asRat J) (frontView r.saved)
  launch : r.one = unit r.saved.value.2
  second : Run ⟨n,x,y⟩ z (shape K n x y).prepare.code
    ((r.one.value.1 : ℚ),parityView r.one.value.2) (preparedView r.input)
  solve : execute (Whole.reservedScript v) r.input.value.2 r.mask r.digits
  third : Run ⟨n,x,y⟩ z (shape K n x y).finish.code (r.input.value.1,r.mask) r.choice
  last : Run ⟨n,x,y⟩ z (back K n x y) (asRat r.saved.value.1,r.choice.value) r.output

def Bundle.tape (r : Bundle v) : Whole.Tape (calls v) :=
  Whole.join r.saved.erase.trace
    (Whole.inner (embed (calls v) r.one.log ++ [.unit .pass]) ++
      Whole.join r.input.erase.trace (Whole.inner r.digits) r.choice.erase.trace)
    r.output.erase.trace

def Bundle.Fits (r : Bundle v) (L : ℕ) :=
  r.saved.Fits L ∧ r.input.Fits L ∧ r.choice.Fits L ∧ r.output.Fits L

/-- Four recorded step counts, the signed solve, seven wiring actions
in each splice, and five operations for supplying the constant one. -/
def Bundle.cost (r : Bundle v) :=
  r.saved.steps.length + r.input.steps.length + ticks r.digits +
    r.choice.steps.length + r.output.steps.length + 7 + 7 + 5

variable {r t : Bundle v}

theorem Driver.clock (h : Driver z v J r) : Whole.ticks r.tape = r.cost := by
  have c : Whole.ticks (Whole.inner (embed (calls v) r.one.log ++ [.unit .pass])) = 5 := by
    rw [h.launch]
    exact Whole.one_time (calls v) r.saved.value.2
  rw [Bundle.tape,Whole.join_time,Whole.append,c,Whole.join_time,Whole.inner_time]
  simp only [Report.length,Bundle.cost]
  omega

theorem Driver.unique (d : (calls v).Deterministic)
    (a : Driver z v J r) (b : Driver z v J t) : r = t := by
  rcases r with ⟨s,p,i,m,l,c,o⟩
  rcases t with ⟨s',p',i',m',l',c',o'⟩
  obtain ⟨ha,hp,hi,hl,hc,ho⟩ := a
  obtain ⟨ga,gp,gi,gl,gc,go⟩ := b
  dsimp only at *
  cases front_injective (ha.unique ga)
  cases hp.trans gp.symm
  cases prepared_injective (hi.unique gi)
  obtain ⟨rfl,rfl⟩ := Scaling.DigitSteps.single _ d hl gl
  cases hc.unique gc
  cases ho.unique go
  rfl

end
end FastLDMI.Audit.Matoya
