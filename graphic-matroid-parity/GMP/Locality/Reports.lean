import GMP.Locality.Observations
import GMP.Locality.Selected

/-!
# Selected positions force loads before returning an observed mask
-/

namespace GMP.Execution.Locality.Prefix

open Ownership

variable {n m L : ℕ} {G : Instance (Fin n) (Fin m)} {z : Trace}

theorem Recorded.selected {build : GraphicCode → GraphicCode}
    {hit : GMP.Input → Trace → Prop} (h : Recorded build hit G z)
    (safe : ∀ H : Instance (Fin n) (Fin m), hit (GMP.encode H) z →
      H.Feasible (GMP.decode m z.1)) :
    4*(GMP.decode m z.1).card ≤ z.2.count .load := by
  obtain ⟨s,small,_,agree⟩ := h
  exact (Keeps.card (keeps_of_output G (GMP.decode m z.1) s
    (fun H same => safe H (agree H same).1))).trans small

theorem compact_loads
    (h : Compact.probe L (GMP.encode G) = (.inl z.1,z.2)) :
    4*(GMP.decode m z.1).card ≤ z.2.count .load := by
  apply (compact_stable G h).selected
  intro H hit
  exact (Wrappers.compact_hit L H Stops.fallback (z := z) hit).2.1

theorem adaptive_loads
    (h : Adaptive.probe L (GMP.encode G) = (.inl z.1,z.2)) :
    4*(GMP.decode m z.1).card ≤ z.2.count .load := by
  apply (adaptive_stable G h).selected
  intro H hit
  exact (Wrappers.adaptive_hit L H Stops.fallback (z := z) hit).2.1

end GMP.Execution.Locality.Prefix
