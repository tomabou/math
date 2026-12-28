import GMP.Local.Double

/-!
# All visible coordinates of a realized exit take the same branch
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

structure Packet (i : ℕ) (z : Node n m) (L : SignalSpace n m) : Prop where
  here : z ∈ h.members i
  aligned : ∀ w, L w ≠ 0 → h.level w = h.level z
  present : ∀ w, L w ≠ 0 → w ∈ h.members i
  common : ∀ j, h.family.keep k j → h.members j ⊂ h.members i →
    ∀ w, L w ≠ 0 → (w ∈ h.members j ↔ z ∈ h.members j)

theorem unit_packet (mz : z ∈ h.members i) : h.Packet i z (atom z) := by
  have eq (w) (nz : atom z w ≠ 0) : z = w := by simpa [atom] using nz
  exact ⟨mz,fun w nz => congrArg h.level (eq w nz).symm,fun w nz => (eq w nz) ▸ mz,
    fun _ _ _ w nz => by rw [eq w nz]⟩

theorem visible_packet (hi : h.family.keep k i) (on : (h.visible i Q).coeff z ≠ 0) :
    h.Packet i z (h.visible i Q).coeff := by
  have w := h.witness hi (h.visible_iff.mp on).1
  refine ⟨(h.visible i Q).located _ on,fun v nz => ?_,(h.visible i Q).located,?_⟩
  · exact (h.projection (h.visible_iff.mp nz).1).1.trans
      (h.projection (h.visible_iff.mp on).1).1.symm
  exact fun _ hj sub _ nz => (h.deep_link w hj sub).common nz on

theorem visible_coefficients (run : Change.Lineage G.matrix s t h.code) (i : ℕ)
    (Q : UMP.Selection m) : h.coefficients (h.visible i Q).coeff = h.lifted i Q := by
  obtain ⟨f,c⟩ := Charted.trace run
  funext u
  apply sum_congr rfl
  intro v _
  change (if h.isTip v then (0:Bit) else h.projected i Q v) * _ = _
  split
  next tip =>
    obtain ⟨e,m,rfl⟩ := tip
    rw [h.silent_tip c (h.dummy_known ⟨e,m,.inl rfl⟩) ⟨e,m,rfl⟩,mul_zero,mul_zero]
  rfl

end GMP.Panels.FrozenChart
