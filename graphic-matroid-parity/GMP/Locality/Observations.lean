import GMP.Locality.Prefix
import GMP.Ownership.Calls

/-!
# Stability of the compact and adaptive observers

At fixed dimensions, a small set of original endpoint slots suffices
to preserve the observed result, the fact of stopping before the
continuation, and the entire physical event list. The set works for
every continuation at once.
-/

namespace GMP.Execution.Locality.Prefix

open Ownership

def Graph (n m : ℕ) (x : GMP.Input) : Prop :=
  ∃ H : Instance (Fin n) (Fin m), x = GMP.encode H

def compactHit (L : ℕ) (x : GMP.Input) (z : Trace) : Prop :=
  Compact.probe L x = (.inl z.1,z.2)

def adaptiveHit (L : ℕ) (x : GMP.Input) (z : Trace) : Prop :=
  Adaptive.probe L x = (.inl z.1,z.2)

variable {L n m : ℕ}

theorem compact : Law (Compact.algorithm L) (Graph n m) (compactHit L) := by
  refine ⟨fun p hp => Wrappers.compact L hp,?_,?_⟩
  · intro x z inside hit p
    obtain ⟨H,rfl⟩ := inside
    exact (Wrappers.compact_hit L H p (z := z) hit).1
  intro p x inside
  obtain ⟨H,rfl⟩ := inside
  exact Wrappers.compact_call L p H

theorem adaptive : Law (Adaptive.algorithm L) (Graph n m) (adaptiveHit L) := by
  refine ⟨fun p hp => Wrappers.adaptive L hp,?_,?_⟩
  · intro x z inside hit p
    obtain ⟨H,rfl⟩ := inside
    exact (Wrappers.adaptive_hit L H p (z := z) hit).1
  intro p x inside
  obtain ⟨H,rfl⟩ := inside
  exact Wrappers.adaptive_call L p H

/-- The same indices work for all graphs with the given dimensions. -/
def Recorded (build : GraphicCode → GraphicCode) (hit : GMP.Input → Trace → Prop)
    (G : Instance (Fin n) (Fin m)) (z : Trace) : Prop :=
  ∃ s : Finset ℕ, s.card ≤ z.2.count .load ∧ (∀ i ∈ s, i < 4*m) ∧
    ∀ H : Instance (Fin n) (Fin m),
      (∀ i ∈ s, (GMP.encode G).2[i]? = (GMP.encode H).2[i]?) →
      hit (GMP.encode H) z ∧ ∀ p, (build p).Executes (GMP.encode H) z

theorem graph {build : GraphicCode → GraphicCode} {hit : GMP.Input → Trace → Prop}
    (law : Law build (Graph n m) hit) (G : Instance (Fin n) (Fin m)) {z : Trace}
    (seen : hit (GMP.encode G) z) : Recorded build hit G z := by
  have ok : Graph n m (GMP.encode G) := ⟨G,rfl⟩
  obtain ⟨s,small,size,same⟩ := observed law (n := n) (a := (GMP.encode G).2) ok seen
  have len := (Endpoints.encode_valid G).1
  refine ⟨s,small,fun i hi => (size i hi).trans_eq len,?_⟩
  intro H matchAt
  exact same (GMP.encode H).2 ⟨H,rfl⟩ (len.trans (Endpoints.encode_valid H).1.symm) matchAt

theorem compact_stable (G : Instance (Fin n) (Fin m)) {z : Trace}
    (h : Compact.probe L (GMP.encode G) = (.inl z.1,z.2)) :
    Recorded (Compact.algorithm L) (compactHit L) G z :=
  graph compact G h

theorem adaptive_stable (G : Instance (Fin n) (Fin m)) {z : Trace}
    (h : Adaptive.probe L (GMP.encode G) = (.inl z.1,z.2)) :
    Recorded (Adaptive.algorithm L) (adaptiveHit L) G z :=
  graph adaptive G h

end GMP.Execution.Locality.Prefix
