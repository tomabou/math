import FastLDMI.Audit.Mass.Transcript
import FastLDMI.Audit.Mass.Process

/-! # Instantiating all remaining lower postconditions -/

open LDMI
namespace FastLDMI.Audit.Mass
open Envelope Reduction Reduction.Physical Whole Global Numeric Numeric.Dispatch History CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 420000

variable {K : Type} [Field K] [DecidableEq K] {n x y W d T : ℕ} {m i : ℕ}
    {p : Global.Bank m i K} {q : Price.Core n x y K}
open Global.Concrete
variable {f : Forest (Price.seat n x y q)} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {l : List (Page q)}
    {v : Vouchers} {k : Global.Prices}

theorem completed : Checks := by
  intro t m K I _ _ _ _ p v k bank
  exact ⟨fun g a e => after_maximum bank g a e,fun g a e => after_release bank g a e,
    fun g a l e f b => after_consume bank g a l e f b,
    fun g a l c d e f b => after_prepare bank g a l c d e f b⟩

variable {z : K → Bool} {a : IntegerAlgorithm} {test : ZeroOracle z}
    {r : ExecutionLog a test n x y}

omit [DecidableEq K] in
theorem bounded_of_evaluates (h : IsSkew J) (e : Evaluates a test J s r) (t : r.cost ≤ T) :
    bounded J s r T := given completed h e t


end
end FastLDMI.Audit.Mass
