import GMP.Locality.Inputs
import GMP.Locality.Guarded
import GMP.Locality.Reports

/-! End-to-end load bounds for optimal outputs on one fixed shape. -/

namespace GMP.Execution.Locality

open Ownership

variable {p : GraphicCode} {n m L : ℕ}
  {G : Instance (Fin n) (Fin m)} {z : Log (Array Bool)}

/-- The code has a layout. Optimality is required only at dimensions n and m. -/
theorem optimum_exec
    (typed : Typed p (.pair .index (.table .index)) (.table .bit))
    (correct : ∀ H : Instance (Fin n) (Fin m),
      H.Maximum (GMP.decode m (p.eval (GMP.encode H)).1))
    (run : p.Executes (GMP.encode G) z) :
    required n m (GMP.decode m z.1).card ≤ z.2.count .load := by
  obtain ⟨s, paid, _, same⟩ := physical typed run
  refine le_trans (Pins.bound (G := G) (s := s) ?_) paid
  intro H cells
  have len := (Endpoints.encode_valid G).1.trans (Endpoints.encode_valid H).1.symm
  have run' : p.Executes (GMP.encode H) z := same _ len cells
  rw [← (p.executes_iff _ _).mp run']
  exact correct H

theorem optimum_safe
    (typed : Typed p (.pair .index (.table .index)) (.table .bit))
    (correct : ∀ H : Instance (Fin n) (Fin m),
      H.Maximum (GMP.decode m (p.eval (GMP.encode H)).1))
    (run : p.Safe (GMP.encode G) z) :
    required n m (GMP.decode m z.1).card ≤ z.2.count .load := by
  obtain ⟨s, paid, _, same⟩ := Guarded.physical typed run
  refine le_trans (Pins.bound (G := G) (s := s) ?_) paid
  intro H cells
  have len := (Endpoints.encode_valid G).1.trans (Endpoints.encode_valid H).1.symm
  have run' : p.Safe (GMP.encode H) z := same _ len cells
  rw [(Code.safe_result run').1]
  exact correct H

namespace Prefix

theorem Recorded.optimum {build : GraphicCode → GraphicCode}
    {hit : GMP.Input → Trace → Prop} (h : Recorded build hit G z)
    (correct : ∀ H : Instance (Fin n) (Fin m), hit (GMP.encode H) z →
      H.Maximum (GMP.decode m z.1)) :
    required n m (GMP.decode m z.1).card ≤ z.2.count .load := by
  obtain ⟨s, paid, _, agree⟩ := h
  refine le_trans (Pins.bound (G := G) (s := s) ?_) paid
  exact fun H cells => correct H (agree H cells).1

theorem compact_lower (h : Compact.probe L (GMP.encode G) = (.inl z.1,z.2)) :
    required n m (GMP.decode m z.1).card ≤ z.2.count .load := by
  apply (compact_stable G h).optimum
  intro H hit
  exact (Wrappers.compact_hit L H Stops.fallback (z := z) hit).2

theorem adaptive_lower (h : Adaptive.probe L (GMP.encode G) = (.inl z.1,z.2)) :
    required n m (GMP.decode m z.1).card ≤ z.2.count .load := by
  apply (adaptive_stable G h).optimum
  intro H hit
  exact (Wrappers.adaptive_hit L H Stops.fallback (z := z) hit).2

end Prefix
end GMP.Execution.Locality
