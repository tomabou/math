import FastLDMI.Blocking.Pipe.Scalar.PanelTime

/-! Read one physical entry directly from its base and pending rank-one pairs, with exact per-entry cost. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

variable {u : Buffer V W K}

def dotStep := readNode 2+fields 4+2*arith1+callWith 4+produce 1
def accessCost (k : ℕ) := fields 4+callWith 4+(test1+produce 1+k*dotStep)+produce 1

theorem dot_eq (i : V) (j : W) (x : K) (q : List (RankOne V W K)) :
    Buffer.dot i j x q = ⟨x+delta q i j,test1+produce 1+q.length*dotStep⟩ := by
  induction q with
  | nil => simp [Buffer.dot,delta]
  | cons t q ih =>
    simp only [Buffer.dot,ih,delta,List.map_cons,List.sum_cons,List.length_cons,
      Result.mk.injEq]
    exact ⟨by abel,by rw [Nat.succ_mul q.length];unfold dotStep;omega⟩

theorem probe (u : Buffer V W K) (i : V) (j : W) :
    u.probe i j = ⟨u.value i j,accessCost u.pending.length⟩ := by
  simp only [Buffer.probe,dot_eq]
  rfl

theorem probe_time (h : u.pending.length ≤ q) (d : 0 < q) :
    accessCost u.pending.length ≤ 50*q := by
  simp only [accessCost,dotStep]
  scalar_charges

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
