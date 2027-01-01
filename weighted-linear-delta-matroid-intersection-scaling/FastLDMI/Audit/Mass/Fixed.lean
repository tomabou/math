import FastLDMI.Audit.Mass.Monotone
import FastLDMI.Audit.Mass.Size
import FastLDMI.Audit.Mass.Supply

/-! # A common integer interval fixed before seeing the execution -/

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

variable {z : K → Bool} {a : IntegerAlgorithm} {test : ZeroOracle z}
    {r : ExecutionLog a test n x y}

def digitsAt (N W T : ℕ) :=
  3*T + 32*(33+Scaling.bits N)*(33+Scaling.bits N+Scaling.bits (W+1))

omit [DecidableEq K] in
def fixed (J : IntegerInput n x y K) (r : ExecutionLog a test n x y) (T : ℕ) : Prop :=
  letI := test.equality
  ∃ q : Price.Core n x y K,
    ∃ eq : (compiled a).pages K n x y = Price.seat n x y q,
      events (Price.rebase eq r.calls)
        (2^digitsAt (inputSize n x y) (maxWeight J) T - 1)

omit [DecidableEq K] in
theorem fixed_of_bounded (h : bounded J s r T) : fixed J r T := by
  letI := test.equality
  obtain ⟨q,_,eq,_,_,data,lt⟩ := h
  refine ⟨q,eq,uniform data ?_⟩
  have p : 0 < inputSize n x y := Nat.succ_pos _
  have g := public_width _ (maxWeight J) T p
  exact Nat.le_sub_one_of_lt (lt.trans_le (Nat.pow_le_pow_right (by decide) g))

omit [DecidableEq K] in
theorem fixed_of_evaluates (h : IsSkew J) (e : Evaluates a test J s r) (t : r.cost ≤ T) :
    fixed J r T := fixed_of_bounded (bounded_of_evaluates h e t)


end
end FastLDMI.Audit.Mass
