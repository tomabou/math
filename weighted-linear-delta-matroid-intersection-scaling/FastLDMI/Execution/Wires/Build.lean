import FastLDMI.Execution.Wires.RetryLoop
import FastLDMI.Execution.Wires.ResizeLoop

/-! # Compiling every service body to a driver

The induction includes a continuation whose operand type depends on
the result of the prefix. No witness for an intermediate operand
or the decision of an iteration is an argument of this compiler. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

def build : {A B : Type} → (c : Subcalls.Code A B) → Driver (compile c).act A B
  | _,_,.expr f => .line (.call (.leaf f))
  | _,_,.decode f => .line (.seq (.call (.leaf f)) .domain)
  | _,_,.bind p f =>
    .save (T := fun u => (compile (f u)).Arg) (a := fun u => (compile (f u)).act)
      p (fun u => build (f u))
  | _,_,.growth w R D => Resize.program w R D
  | _,_,.trials w d => Retry.program w d

theorem expr_run {f : A → Pulse B} {x : A} {y : B} {l : Script A} :
    (Line.call (.leaf f)).Fires x y l ↔ (Listing.expr f).run x y l := by
  rw [Line.fires_call]
  rfl

theorem decode_run {f : A → Pulse (Option B)} {x : A} {y : B} {l : Script A} :
    (Line.seq (.call (.leaf f)) .domain).Fires x y l ↔ (Listing.decode f).run x y l := by
  simp only [Line.Fires,Line.run,Option.bind_eq_bind,Option.bind_some,pure,Port.issue,Port.key]
  change (do
    let (z,u) ← (f x).val.map fun w => (w,([] : Script A))
    return (z,input x ++ u)) = some (y,l) ↔
    (f x).val = some y ∧ l = input x
  cases (f x).val <;> simp [eq_comm]

theorem build_exact {c : Subcalls.Code A B} {x : A} {y : B} {l : Script (compile c).Arg} :
    (build c).Runs x y l ↔ (compile c).run x y l := by
  induction c with
  | expr f => exact expr_run
  | decode f => exact decode_run
  | bind p f ih =>
    rw [build,Driver.Runs]
    apply exists_congr
    intro v
    exact and_congr (ih p.val) Iff.rfl
  | growth w R D => exact Resize.exact_run
  | trials w d => exact Retry.exact_run

end
end FastLDMI.Wires
