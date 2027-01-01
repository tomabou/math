import FastLDMI.Audit.Mass.Reports
import FastLDMI.Audit.Mass.Physical
import FastLDMI.Audit.MassHigh.Public

/-! # From the compiled execution to all reported forest prices -/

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

def events (f : Forest (Price.seat n x y q)) (b : ℕ) : Prop :=
  (∀ x ∈ Price.segments f, Price.Enclosed x b) ∧
    History.Seen History.rawPrices (Price.requests f) b ∧
    ∀ a ∈ Price.requests f, Price.Verified (p:=q) a b

omit [DecidableEq K] in
def bounded (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (r : ExecutionLog a test n x y) (T : ℕ) : Prop :=
  letI := test.equality
  let d := (256*421)*inputSize n x y
  let W := maxWeight J
  ∃ q : Price.Core n x y K, Price.Appropriate n x y q ∧
    ∃ eq : (compiled a).pages K n x y = Price.seat n x y q,
      let f := Price.rebase eq r.calls
      let b := History.diameter d W (Price.distance f)
      r.cost = (prepareDims (compiled a).degree n x y).ticks + 1 + CallTree.total f ∧
      Price.Safe J s f ∧ events f b ∧ b < 2^width d W T

omit [DecidableEq K] in
theorem given (u₀ : Checks) (h : IsSkew J) (e : Evaluates a test J s r) (t : r.cost ≤ T) :
    bounded J s r T := by
  letI := test.equality
  obtain ⟨q,eq,ok,v,k,w⟩ := compiled_installed physical a K n x y
  have g : Price.Body ((compiled a).pages K n x y) J s r.calls := e.1
  obtain ⟨body,ct⟩ := Price.Body.move eq g
  have p := Price.safe ok h body
  have time := (Price.cost e).trans (congrArg (_ + ·) ct.symm)
  exact ⟨q,ok,eq,time,p,⟨p.2.1.nodes,p.2.1.seen,p.2.1.verified⟩,
    variation_bound w (u₀ w) ok h p (by omega)⟩


end
end FastLDMI.Audit.Mass
