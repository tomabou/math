import GMP.Time.Search.MiniOutcome

/-!
# Draining the reservation calendar or running one old-position prepass
-/

namespace GMP.Search.Mini.Local

open GMP.Cost GMP.Queries.Digit

def blank : Signal := (false,0,0,0)
def settle (z : Input) : Run (Input × Array Signal) :=
  Cost.bind (pairBudget z.1.1) fun n => Drain.run pulse blank (n,z)

theorem signal_scalar : Scalar Bit Signal := by repeat' constructor
theorem ledger_scalar : Scalar Bit Ledger := by repeat' constructor
theorem settle_checked : Checked Bit settle := by
  certify_cost [pairBudget_expr,Drain.run_checked pulse blank pulse_expr ledger_scalar signal_scalar]

variable {b : System} {e : Control} {s : Phase} {m : Ledger}

theorem rule (g : b.Displays e) :
    Drain.Rule pulse e (Phase.Shows b.k) (Phase.Act b) (Phase.done b) (Phase.left b.k) 216 :=
  ⟨fun h => pulse_spec g h,fun _ => pulse_cost _⟩

theorem settle_spec (g : b.Displays e) (h : s.Shows b.k m) :
    ∃ m' a w d, settle (e,m) = (((e,m'),a),d) ∧ w.Shows b.k m' ∧
      Phase.History b s a.toList w ∧ d ≤ 9+226*(a.size+1) := by
  have bound : s.left b.k < b.k*b.k+b.k*b.k+1 :=
    Nat.lt_succ_of_le (Nat.add_le_add (remaining_le ..) (remaining_le ..))
  obtain ⟨m',a,w,d,q,z,trace,fee⟩ := (rule g).spec blank h bound
  refine ⟨m',a,w,5+d+1,?_,z,trace,?_⟩
  · simp only [settle,Cost.bind,g.valid.pairBudget,q]
  omega

end GMP.Search.Mini.Local

