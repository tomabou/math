import FastLDMI.Audit.Price.Setting

/-! # Exposing the installed engine and the exact body clock of a public execution -/

open LDMI Finset
namespace FastLDMI.Audit.Price
open Scaling Numeric Global Numeric.Entry Numeric.Dispatch Global.Concrete
  Envelope Reduction.Physical

set_option synthInstance.maxSize 2700
set_option maxRecDepth 3700
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [DecidableEq K] {D n x y i m W f : ℕ}
    {q : Global.Bank m i K} {v : Vouchers} {k : Prices} {ε : ℝ}

noncomputable section

variable {z : K → Bool} {P : Program} {a : IntegerAlgorithm}
    {J : IntegerInput n x y K} {test : ZeroOracle z} {s : LDMI.Result n x y}
    {r : ExecutionLog a test n x y}

omit [DecidableEq K] in
theorem cost (e : Evaluates a test J s r) :
    r.cost = (prepareDims (compiled a).degree n x y).ticks + 1 +
      CallTree.total r.calls := by
  have st := compiled_stable a
  have b : (compiled a).executes test J s r := e
  exact (Operational.same_duration st b).trans (Program.Transcript.clocks st b)

variable {w : Backend n x y K} {l : CallTree.Forest w}

open CallTree

def Body (w : Backend n x y K) (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (l : CallTree.Forest w) : Prop := Whole.outer w J s (forget l)

theorem Body.exec (hj : IsSkew J) (b : Body w J s l) :
    Reduction.Exec w.task J s (CallTree.total l) :=
  (Whole.outer_iff w hj s _).mp ⟨_,b,(total_eq l).symm⟩

/-- Equality transports the entire dependent type of the public transcript.
It is enough to reason about one concrete backend, even in statements about
the exact commands of that transcript. -/
def rebase {v : Backend n x y K} (e : w = v) (l : CallTree.Forest w) : CallTree.Forest v :=
  e ▸ l

theorem Body.move {v : Backend n x y K} (eq : w = v) (b : Body w J s l) :
    Body v J s (rebase eq l) ∧ CallTree.total (v:=v) (rebase eq l) = CallTree.total l := by
  cases eq
  exact ⟨b,rfl⟩

omit [DecidableEq K] in
theorem body (e : Evaluates a test J s r) :
    letI := test.equality
    ∃ q : Core n x y K, Appropriate n x y q ∧
      ∃ eq : (compiled a).pages K n x y = seat n x y q,
        Body (seat n x y q) J s (rebase eq r.calls) ∧
        r.cost = (prepareDims (compiled a).degree n x y).ticks + 1 +
          CallTree.total (v:=seat n x y q) (rebase eq r.calls) := by
  letI := test.equality
  obtain ⟨q,eq,p⟩ := compiled_certified a K n x y
  have g : Body ((compiled a).pages K n x y) J s r.calls := e.1
  obtain ⟨u,v⟩ := Body.move eq g
  refine ⟨q,p,eq,u,?_⟩
  exact (cost e).trans (congrArg (_ + ·) v.symm)

end
end FastLDMI.Audit.Price
