import GMP.Time.Search.MiniImmediate
import GMP.Time.Search.MiniSeal

/-!
# Processing a whole new high turn
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Local.Turn

def run (z : Request) : Run (Request × Array Signal) :=
  Cost.bind (pairBudget z.1.1) fun n => Drain.run pulse blank (n,z)

theorem parts_scalar : Scalar Bit Parts := .pair .index .index
theorem run_checked : Checked Bit run := by
  certify_cost [pairBudget_expr,Drain.run_checked pulse blank pulse_expr parts_scalar signal_scalar]

variable {b : System} {e : Control} {s : State} {m : Parts}

theorem rule (g : b.Displays e) :
    Drain.Rule pulse e (Valid b.k) (Act b) (done b) (left b.k) 186 :=
  ⟨fun h => pulse_spec g h,fun _ => pulse_cost _⟩

theorem run_spec (g : b.Displays e) (h : Valid b.k m s) :
    ∃ m' a w d, run (e,m) = (((e,m'),a),d) ∧ Valid b.k m' w ∧
      History b s a.toList w ∧ d ≤ 9+196*(a.size+1) := by
  have bound : left b.k s < b.k*b.k+b.k*b.k+1 := by
    unfold left
    have := remaining_le b.k s.scan
    omega
  obtain ⟨m',a,w,d,q,z,trace,fee⟩ := (rule g).spec blank h bound
  refine ⟨m',a,w,5+d+1,?_,z,trace,?_⟩
  · simp only [run,Cost.bind,g.valid.pairBudget,q]
  omega

end Local.Turn

end GMP.Search.Mini

