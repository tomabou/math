import FastLDMI.Audit.Field.Boundary
import LDMI.Uniform

/-! The field, the equality instance, the zero oracle and all size
parameters can be erased while retaining the complete control trees. -/
namespace FastLDMI.Audit.FieldCheck
open LDMI Reduction Reduction.Physical

set_option synthInstance.maxSize 1800
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {n x y : ℕ} {K : Type} [Field K] [DecidableEq K] {z : K → Bool}

def forward (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :=
  LDMI.Control.seq (Skew.CodeGen.grow K ℚ n x y).form
    (.pair .skip (Compile.transform (grid K ℚ n (x+1) (y+1))).form)

def reverse (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :=
  LDMI.Control.seq (Compile.answer (grid K ℚ n (x+1) (y+1))).form
    (Skew.CodeGen.shrink K ℚ n x y).form

def frames (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) : Control × Control × Control × Control :=
  (forward K n x y,(shape K n x y).prepare.form,(shape K n x y).finish.form, reverse K n x y)

private def cuts : Control → Control × Control
  | .seq (.pair _ (.seq (.pair _ (.pair toParity _)) _)) fromParity => (toParity,fromParity)
  | _ => (.skip,.skip)

private theorem sides (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    ((Compile.transform (grid K ℚ n x y)).form,(Compile.answer (grid K ℚ n x y)).form) =
    cuts (LDMI.program K ℚ n x y).form := by
  unfold LDMI.program
  rfl

private theorem outer_fixed (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    (forward K n x y,reverse K n x y) = (forward ℚ 0 0 0,reverse ℚ 0 0 0) := by
  obtain ⟨d,H⟩ := LDMI.commonControl
  have e := (sides K n (x+1) (y+1)).trans ((congrArg cuts
    ((H K ℚ n (x+1) (y+1)).trans (H ℚ ℚ 0 (0+1) (0+1)).symm)).trans
      (sides ℚ 0 (0+1) (0+1)).symm)
  unfold forward reverse
  rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]
  rfl

/- Mirror LDMI.Uniform's final definitional check. The elaborator
constructs only `Eq.refl`. The kernel checks its type against the
original universally quantified goal. -/
set_option maxHeartbeats 10000000 in
open Lean Elab Tactic Meta in
theorem frames_eq (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    frames K n x y = frames ℚ 0 0 0 := by
  unfold frames
  rw [(Prod.mk.inj (outer_fixed K n x y)).1,(Prod.mk.inj (outer_fixed K n x y)).2]
  run_tac
    closeMainGoalUsing `rfl fun t _ => do
      let some (_, lhs, _) := (← instantiateMVars t).eq? | throwError "expected equality"
      mkEqRefl lhs

end FastLDMI.Audit.FieldCheck
