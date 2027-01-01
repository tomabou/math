import FastLDMI.Audit.Field.Control

/-! Four concrete control trees, common to all sizes and all fields. -/
namespace FastLDMI.Audit.FieldCheck
open LDMI Reduction Reduction.Physical

set_option synthInstance.maxSize 1800
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [DecidableEq K] {z : K → Bool}

theorem tree {A B : Type} {f : A → B} (h : ZeroOracle z) (p : Code (arithmetic K ℚ) f) :
    (fromTest h p).control = p.control :=
  (cast_bounds (compatible ℚ h) p ⟨0,0,0⟩ 0).2.2.2.2

theorem input (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    (front K n x y).control = forward K n x y := by
  unfold front forward
  simp only [Code.control, Atom.control, Prog.control_eq]

theorem output (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    (back K n x y).control = reverse K n x y := by
  unfold back reverse
  simp only [Code.control, Prog.control_eq]

theorem fixed (h : ZeroOracle z) (n x y : ℕ) :
    let w := shape K n x y
    ((fromTest h (front K n x y)).control,
      (fromTest h w.prepare.code).control,
      (fromTest h w.finish.code).control,
      (fromTest h (back K n x y)).control) = frames ℚ 0 0 0 := by
  simp only [tree,input,output,Prog.control_eq]
  exact frames_eq K n x y

end FastLDMI.Audit.FieldCheck
