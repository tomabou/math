import FastLDMI.Audit.Field.Primitive

/-! The actual outer and inner splices use the four translated programs.
This identity has no hypothesis on the answer of the inner controller. -/

namespace FastLDMI.Audit.FieldCheck
open LDMI Reduction Reduction.Physical

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 500000

variable {n x y : ℕ} {K : Type} [Field K] [DecidableEq K] {z : K → Bool}

def pass (h : ZeroOracle z) (r : Stage n x y K) : Relation n x y K :=
  let w := shape K n x y
  Signed.withOne (Splice.exec (fromTest h w.prepare.code)
    (fromTest h w.finish.code) (Signed.view r))

theorem pass_exact (h : ZeroOracle z) (r : Stage n x y K) :
    pass h r = stage r := by
  simp only [pass,stage,fromTest_splice]

def outer (h : ZeroOracle z) (r : Stage n x y K) (x₀ : IntegerInput n x y K)
    (s : LDMI.Result n x y) (t : ℕ) : Prop :=
  Splice.exec (fromTest h (front K n x y)) (fromTest h (back K n x y))
    (pass h r) (asRat x₀) s t

theorem outer_exact (h : ZeroOracle z) (r : Stage n x y K) (x₀ : IntegerInput n x y K)
    (s : LDMI.Result n x y) (t : ℕ) :
    outer h r x₀ s t ↔ Reduction.Exec (stage r) x₀ s t := by
  unfold outer Reduction.Exec
  rw [fromTest_splice,pass_exact]

end FastLDMI.Audit.FieldCheck
