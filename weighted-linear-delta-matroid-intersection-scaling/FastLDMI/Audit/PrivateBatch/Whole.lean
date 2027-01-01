import FastLDMI.Audit.PrivateBatch.Public
import FastLDMI.Audit.PrivateBatch.Mirror
import FastLDMI.Execution.Subcall.Operational
import FastLDMI.Execution.Frame.Positive

/-! # An entire replay with the private workers

The already executed controller supplies the service requests. The
correspondence retains their arguments, results, order and the actual
non-batch tapes. It does not assert that the resulting clock equals the
old clock when a pivot was made.
-/

open LDMI
namespace FastLDMI.Audit.PrivateBatch
open Global Global.Concrete Subcalls
noncomputable section

set_option maxHeartbeats 450000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500

theorem public_upgrade (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) :
    Upgrades (tables a K n x y) (execute a K n x y) (difference a K n x y) (issued a K n x y) :=
  ⟨aligned a K n x y, fun ⦃_ _ _ _ _⦄ z => layout a K n x y z⟩

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {r : ExecutionLog a test n x y}
    {l q : List Token} {j : List (Call n x y K)}

/-- The same execution log and boundary stream occur on both sides.
Only requests at the batch entry can change their instructions. -/
def Whole (a : IntegerAlgorithm) (test : ZeroOracle z)
    (r : ExecutionLog a test n x y) (l : List Token) (j : List (Call n x y K)) (q : List Token) :=
  letI := test.equality
  ∃ t, Boundary.Replay ((compiled a).selected K n x y) r.operations t ∧
    Mirror (tables a K n x y) (execute a K n x y) t l j q

theorem reroute (u : Instructions a test r l) : ∃ j q, Whole a test r l j q := by
  letI := test.equality
  obtain ⟨t,e,h⟩ := u
  obtain ⟨j,q,f⟩ := all_services (public_upgrade a K n x y) h
  exact ⟨j,q,t,e,f⟩

theorem whole_clock (u : Instructions a test r l) (e : Whole a test r l j q) :
    letI := test.equality
    clock q + saved (difference a K n x y) j = r.cost ∧
    clock q + 29*j.length ≤ r.cost ∧
    (j.map fun z => (issued a K n x y z).time).sum ≤ clock q ∧
    q.filterMap Token.external = l.filterMap Token.external := by
  letI := test.equality
  obtain ⟨_,_,h⟩ := e
  have b := public_upgrade a K n x y
  obtain ⟨p,t⟩ := mirror_cost b h
  have k := p.trans u.cost.1.symm
  exact ⟨k,(Nat.add_le_add_left (lower a K n x y j) _).trans_eq k,mirror_covered b h,t⟩

theorem whole_interval (e : Whole a test r l j q) {o : Call n x y K} (mem : o ∈ j) :
    letI := test.equality
    let d := axis n x y
    ∃ (s : Site _ K) (u v : List Token),
      q = u ++ ((s.segment d).items.map item).map token ++ v ∧
      difference a K n x y o + (8*d.len+3) = 4*d.len^2 + 5*apart d (s.rowMap d) := by
  letI := test.equality
  obtain ⟨_,_,h⟩ := e
  obtain ⟨L,R,t⟩ := mirror_interval (public_upgrade a K n x y) h mem
  obtain ⟨s,L',R',u,g⟩ := (prices a K n x y o).2.2.2
  refine ⟨s,L ++ (L'.map item).map token,(R'.map item).map token ++ R,?_,g⟩
  rw [t,u]
  simp only [List.map_append,List.append_assoc]

/-- No precondition beyond the actual end-to-end run. The three clocks are
connected pointwise, without an asymptotic weakening or an idle instruction. -/
theorem evaluated (e : Evaluates a test J s r) :
    letI := test.equality
    ∃ l j q, Instructions a test r l ∧ Whole a test r l j q ∧
      clock q + saved (difference a K n x y) j = r.cost ∧ clock q + 29*j.length ≤ r.cost ∧
      (j.map fun z => (issued a K n x y z).time).sum ≤ clock q ∧
      q.filterMap Token.external = l.filterMap Token.external := by
  letI := test.equality
  have pos : ∀ j ∈ CallTree.jobs r.operations, 0 < j.ticks := by
    rw [Global.Program.Transcript.operations,Operational.stream,CallTree.skip_steps]
    exact (ServiceTime.compiled_certified a).job_positive e
  have d : r.Detailed := Operational.subcall_detail (tables a)
    (Operational.expanded (Boundary.compiled_productive a) e pos)
  obtain ⟨l,u⟩ := instructions_exist a test d
  obtain ⟨j,q,h⟩ := reroute u
  exact ⟨l,j,q,u,h,whole_clock u h⟩


end
end FastLDMI.Audit.PrivateBatch
