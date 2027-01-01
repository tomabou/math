import FastLDMI.Complete
import FastLDMI.Audit.CallTree.Operational

/-! # A single execution record for numeric setup and every nested call -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 290000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s u : LDMI.Result n x y}

/-- The outer controller and the expanded events of the body. The
setup steps are those of the numerical interpreter used to install the
procedure. The reduction and calls are counted only at the expanded
level. -/
def Global.Program.Transcript.operations (r : P.Transcript test n x y) :
    List CallTree.Piece := stream (erase r) r

def Global.Program.Transcript.cost (r : P.Transcript test n x y) : ℕ :=
  CallTree.duration r.operations

/-- The traces of the fixed algorithm retain both the ordered tree of
invocations and its detailed events. -/
abbrev ExecutionLog (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) :=
  (compiled a).Transcript test n x y

/-- The controller takes the supplied input. The body of each call is
then executed by the action interpreter. No solution predicate or clock
bound occurs in these rules. -/
def Evaluates (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y) (r : ExecutionLog a test n x y) :
    Prop := (compiled a).executes test J s r

end
end FastLDMI

