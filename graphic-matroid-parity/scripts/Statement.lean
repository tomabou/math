import GMP
import Lean

/-!
# Independent restatement of the release theorem

Write out the raw input encoding, multigraph leaf criterion, selection
of both edges, exact optimum, single execution and cost bound. In
particular, the displayed vertex count and pair count belong to the
original instance. This check calls no reduction or solver subroutine.
-/

namespace ProjectReview

abbrev EdgeData (n m : ℕ) := Fin m × Bool → Fin n × Fin n

def raw {n m : ℕ} (e : EdgeData n m) : ℕ × Array ℕ :=
  (n,Array.ofFn fun j : Fin (4*m) =>
    let label : Fin m := ⟨j.val/4,by omega⟩
    let first := e (label,false)
    let second := e (label,true)
    if j.val % 4 = 0 then first.1.val
    else if j.val % 4 = 1 then first.2.val
    else if j.val % 4 = 2 then second.1.val else second.2.val)

def forest {n m : ℕ} (e : EdgeData n m) (pairs : Finset (Fin m)) : Prop :=
  ∀ T ⊆ pairs ×ˢ (Finset.univ : Finset Bool), T.Nonempty →
    ∃ v : Fin n, (∑ j ∈ T,
      ((if (e j).1 = v then 1 else 0) + (if (e j).2 = v then 1 else 0) : ℕ)) = 1

def statement : Prop :=
  ∃ c : GMP.Execution.Code (ZMod 2) (ℕ × Array ℕ) (Array Bool),
  ∃ p : (ℕ × Array ℕ) → Array Bool × ℕ, GMP.Cost.Checked (ZMod 2) p ∧
    (∀ x z, c.Executes x z ↔ c.eval x = z) ∧
    ∃ D : ℕ, 0 < D ∧
      (∀ x, GMP.Execution.erase (c.base.eval x) = p x ∧
        (c.eval x).1 = (p x).1 ∧
        GMP.Execution.ScalarTrace.Expands D (c.base.eval x).2 (c.eval x).2 ∧
        (p x).2 ≤ (c.eval x).2.length ∧ (c.eval x).2.length ≤ D*(p x).2) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (e : EdgeData n m),
      ∃! z, c.Executes (raw e) z ∧
        let J := Finset.univ.filter (fun i : Fin m => z.1[i.val]?.getD false)
        z.1.size = m ∧
        (forest e J ∧ ∀ K : Finset (Fin m), forest e K → K.card ≤ J.card) ∧
        (z.2.length : ℝ) ≤ C * (if n = 0 then 1 else
          (n : ℝ) + (m : ℝ) * Real.sqrt n * Real.log (2 * (n : ℝ)))

private theorem expand (target : GMP.MainStatement) : statement := by
  obtain ⟨c,C,pos,ok⟩ := GMP.main_iff.mp target
  obtain ⟨D,hD,control⟩ := c.same
  refine ⟨c,c.base.measured,c.base.sound,c.executes_iff,D,hD,?_,C,pos,?_⟩
  · intro x
    have h := control x
    exact ⟨rfl,h.result,h.events,h.lower,h.upper⟩
  intro n m e
  simp only [GMP.Execution.Code.executes_iff]
  exact ok n m ⟨e⟩

open Lean in
run_cmd do
  let env ← getEnv
  let some (.thmInfo d) := env.find? ``GMP.main
    | throwError "GMP.main must be an imported theorem"
  unless d.levelParams.isEmpty && d.type == mkConst ``GMP.MainStatement do
    throwError "expected GMP.main : GMP.MainStatement with no parameters"
  let some origin := env.getModuleIdxFor? d.name
    | throwError "the theorem must belong to the imported project"
  unless (Name.mkSimple "GMP").isPrefixOf env.header.moduleNames[origin.toNat]! do
    throwError "GMP.main must be declared by this project"

theorem verified : statement := expand GMP.main

#print axioms GMP.Execution.Ownership.endpoints
#print axioms GMP.Execution.Code.realize
#print axioms GMP.Execution.Code.eval
#print axioms GMP.Cost.Sparse.representable
#print axioms GMP.Execution.Code.executes_iff
#print axioms GMP.Execution.Code.terminates
#print axioms GMP.Execution.Code.ordered
#print axioms GMP.Execution.Code.operation_order
#print axioms GMP.Execution.Table.header_eval
#print axioms GMP.Execution.Table.cellTerm_eval
#print axioms GMP.Execution.Table.putCells_eval
#print axioms GMP.Execution.Table.implement
#print axioms GMP.Execution.ScalarTerm.protect_spec
#print axioms GMP.Execution.Code.protect_spec
#print axioms GMP.Execution.Code.buildRows_exact
#print axioms GMP.Execution.Code.explicit_noFill
#print axioms GMP.Execution.Code.explicit_spec
#print axioms GMP.Execution.Table.implement_protected
#print axioms GMP.Screen.front
#print axioms GMP.Screen.compile
#print axioms GMP.Screen.probe
#print axioms GMP.Screen.exact_run
#print axioms GMP.screened
#print axioms GMP.main
#print axioms GMP.guarded
#print axioms GMP.overhead
#print axioms GMP.Execution.Constants.runs
#print axioms GMP.unit_literals
#print axioms GMP.Execution.Code.safe_result
#print axioms GMP.safe_access
#print axioms GMP.simplified
#print axioms GMP.Shortcut.inspect_cost
#print axioms GMP.Shortcut.small
#print axioms GMP.Shortcut.complete
#print axioms GMP.Shortcut.exact_price
#print axioms GMP.observable
#print axioms GMP.Compact.probe
#print axioms GMP.Compact.execution
#print axioms GMP.Compact.complete
#print axioms GMP.Compact.exact_outer
#print axioms GMP.Compact.exact_price
#print axioms GMP.Compact.miss_price
#print axioms GMP.compact
#print axioms GMP.Execution.Ownership.Stops.compile
#print axioms GMP.Adaptive.Trace.probe_splice
#print axioms GMP.Adaptive.Trace.execution_splice
#print axioms GMP.Adaptive.probe
#print axioms GMP.Adaptive.execution
#print axioms GMP.Adaptive.complete
#print axioms GMP.Adaptive.square_le
#print axioms GMP.adaptive
#print axioms GMP.Execution.Locality.program
#print axioms GMP.Execution.Locality.gather
#print axioms GMP.Execution.Locality.physical
#print axioms GMP.Execution.Locality.equality
#print axioms GMP.Execution.Locality.necessary
#print axioms GMP.Execution.Locality.required_exec
#print axioms GMP.Execution.Locality.selected_exec
#print axioms GMP.Execution.Locality.Joining.extend
#print axioms GMP.Execution.Locality.Joining.capacity
#print axioms GMP.Execution.Locality.Joining.characterize
#print axioms GMP.Execution.Locality.Joining.Certifies.lower
#print axioms GMP.Execution.Locality.pins_criterion
#print axioms GMP.Execution.Locality.Pins.bound
#print axioms GMP.Execution.Locality.optimum_exec
#print axioms GMP.Execution.Locality.optimum_safe
#print axioms GMP.Execution.Locality.attain
#print axioms GMP.Execution.Locality.attain_array
#print axioms GMP.Execution.Locality.forest_loads
#print axioms GMP.Execution.Locality.Prefix.screen_stable
#print axioms GMP.Execution.Locality.Prefix.shortcut_stable
#print axioms GMP.Execution.Locality.Prefix.compact_stable
#print axioms GMP.Execution.Locality.Prefix.adaptive_stable
#print axioms GMP.Execution.Locality.Prefix.compact_lower
#print axioms GMP.Execution.Locality.Prefix.adaptive_lower
#print axioms GMP.Execution.Locality.Trials.candidates
#print axioms GMP.Execution.Locality.Guarded.equality
#print axioms GMP.Execution.Locality.First.mandatory
#print axioms GMP.Execution.Ownership.Wrappers.adaptive
#print axioms GMP.Execution.Ownership.Wrappers.compact
#print axioms GMP.Execution.Ownership.Wrappers.compact_mask
#print axioms GMP.Execution.Ownership.Wrappers.adaptive_mask
#print axioms GMP.Execution.Ownership.Wrappers.compact_call
#print axioms GMP.Execution.Ownership.Wrappers.adaptive_call
#print axioms GMP.sensitive
#print axioms verified

end ProjectReview
#print axioms GMP.Execution.Strict.solve
#print axioms GMP.Execution.Strict.Statement.safe
#print axioms GMP.safeguarded
