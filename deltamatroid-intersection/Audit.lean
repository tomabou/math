import Delta
import Lean.Util.CollectAxioms

-- Build this separately from the proofs. The checks below inspect the
-- transitive dependencies of the theorems, including imported proof terms.
#print axioms Delta.weighted_delta_intersection
#print axioms Delta.Projection.weighted_projected_intersection
#print axioms Delta.cubic_delta_intersection
#print axioms Delta.strassen_delta_intersection
#print axioms Delta.unweighted_delta_intersection
#print axioms Delta.fixed_label_program
#print axioms Delta.Input.good_label_count
#print axioms Delta.Input.attachedDet_eq
#print axioms Delta.Example.triangle_formula
#print axioms Delta.Accounting.array_spec
#print axioms Delta.Exhaustive.tree
#print axioms Delta.recover
#print axioms Delta.kernel
#print axioms Delta.uniform_fast
#print axioms Delta.Seed.prepare
#print axioms Delta.SplitField.simulate
#print axioms Delta.Plan.realizeWith
#print axioms Delta.MulProgram.certified
#print axioms Delta.Strassen.program

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[
    ``Delta.weighted_delta_intersection, ``Delta.Projection.weighted_projected_intersection,
    ``Delta.cubic_delta_intersection,
    ``Delta.strassen_delta_intersection, ``Delta.unweighted_delta_intersection,
    ``Delta.fixed_label_program, ``Delta.Input.good_label_count, ``Delta.Input.attachedDet_eq,
    ``Delta.Example.triangle_formula,
    ``Delta.Accounting.array_spec, ``Delta.Exhaustive.tree, ``Delta.recover,
    ``Delta.kernel, ``Delta.uniform_fast, ``Delta.Seed.prepare,
    ``Delta.SplitField.simulate, ``Delta.Plan.realizeWith, ``Delta.MulProgram.certified,
    ``Delta.Strassen.program]
  for target in targets do
    let illegal := (← collectAxioms target).filter (fun a => !(allowed.contains a))
    unless illegal.isEmpty do
      throwError "{target} has unexpected axioms {illegal}"
  logInfo m!"Axiom check passed for {targets.size} declarations."
