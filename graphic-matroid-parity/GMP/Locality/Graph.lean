import GMP.Locality.Change
import GMP.Locality.Endpoint
import GMP.Solver.Scalar

/-!
# Four loads per label on every forest input

The hypotheses concern one fixed pair of dimensions. A solver for
those dimensions has to distinguish each of the single-slot changes
in `necessary`. Its one run on the forest therefore has to pay for
all four endpoint slots of each pair.
-/

namespace GMP.Execution.Locality

open Ownership Finset Endpoints

variable {n m : ℕ} {p : GraphicCode}

/-- A lower bound on scalar loads for any program with the indicated
layout and optimality guarantees. -/
theorem all_required
    (typed : Typed p (.pair .index (.table .index)) (.table .bit))
    (correct : ∀ H : Instance (Fin n) (Fin m), H.Maximum (GMP.decode m (p.eval (GMP.encode H)).1))
    (G : Instance (Fin n) (Fin m)) (forest : G.Feasible univ) :
    4*m ≤ (p.eval (GMP.encode G)).2.count .load := by
  obtain ⟨s,small,_,ok⟩ := endpoint typed n (GMP.encode G).2
  apply covers small
  intro i hi
  by_contra missing
  obtain ⟨b,hb,same,different⟩ := necessary (fun x => (p.eval x).1) correct G forest i hi
  have size := (encode_valid G).1.trans hb.1.symm
  have run := ok b size (fun j hj => same j (fun eq => missing (eq ▸ hj)))
  exact different (congrArg Prod.fst run)

/-- The lower bound holds for the log in the physical execution relation. -/
theorem required_exec
    (typed : Typed p (.pair .index (.table .index)) (.table .bit))
    (correct : ∀ H : Instance (Fin n) (Fin m), H.Maximum (GMP.decode m (p.eval (GMP.encode H)).1))
    (G : Instance (Fin n) (Fin m)) (forest : G.Feasible univ)
    {z : Log (Array Bool)} (run : p.Executes (GMP.encode G) z) :
    4*m ≤ z.2.count .load := by
  rw [← (p.executes_iff _ _).mp run]
  exact all_required typed correct G forest

end GMP.Execution.Locality
