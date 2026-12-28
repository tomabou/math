import GMP.Locality.Forest
import GMP.Locality.Graph
import GMP.Ownership.Stops

/-!
# Semantic lower bound on the actual first test

Fix the dimensions temporarily and set the final exhaustive cutoff
equal to m. This auxiliary program has an explicit layout derivation
and is correct at the fixed dimensions. On a forest its first test
succeeds, so none of the remaining tests is run. The four loads per
label forced by sensitivity all lie before the first dispatch.
-/

namespace GMP.Execution.Locality

open Ownership

variable {n m : ℕ}

theorem small_loads (L : ℕ) (short : m ≤ L) (G : Instance (Fin n) (Fin m))
    (forest : G.Feasible Finset.univ) :
    4*m ≤ ((Shortcut.compile (Shortcut.tests L) Stops.fallback).eval (GMP.encode G)).2.count
      .load :=
  all_required (Stops.compile L Stops.typed_fallback) (Stops.correct L Stops.fallback short)
    G forest

private theorem paid (f : Shortcut.Check) (fs : List Shortcut.Check) (p : GraphicCode)
    (x : GMP.Input) (yes : (f.eval x).1.2 = true) :
    ((Shortcut.compile (f :: fs) p).eval x).2.count .load = (f.eval x).2.count .load := by
  rw [Shortcut.execution]
  simp [Shortcut.probe,yes,Shortcut.finish]

theorem forest_loads (G : Instance (Fin n) (Fin m))
    (forest : G.Feasible Finset.univ) :
    4*m ≤ (Screen.front.eval (GMP.encode G)).2.count .load := by
  have yes : (Screen.front.eval (GMP.encode G)).1.2 = true :=
    congrArg Prod.snd (forest_front G forest)
  exact (small_loads m le_rfl G forest).trans_eq
    (paid Screen.front [SpanCheck.front false,SpanCheck.front true,Enumerate.front m]
      Stops.fallback (GMP.encode G) yes)

end GMP.Execution.Locality
