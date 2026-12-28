import GMP.Panels.BagBound
import GMP.Panels.DivideLift

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

open UMP.Shell.Chain Subdivision

namespace Draft

variable {h}
noncomputable def unit (d : h.Draft) := h.standard d.group d.key
noncomputable def exitName (d : h.Draft) := h.outlet d.group d.step d.unit

theorem ages (d : h.Draft) :
    h.age d.input = h.inAltitude d.group d.step ∧
      h.age d.exitName = h.altitude d.group d.step :=
  ⟨h.age_in d.live.2.1,h.age_out d.live.2.1 d.unit⟩

theorem labels (d : h.Draft) :
    h.age d.input + h.age d.exitName = 2*k+2 ∧
    0 < h.age d.input ∧ 0 < h.age d.exitName := by
  rw [d.ages.1,d.ages.2,inAltitude,altitude]
  have := h.extent d.live
  omega

theorem index (d : h.Draft) :
    h.indexLevel d.group d.step = min (h.age d.input) (h.age d.exitName) := by
  rw [d.ages.1,d.ages.2,indexLevel,min_comm]

theorem meeting (d : h.Draft) : h.age d.exitName = k+1 ↔ h.age d.input = k+1 := by
  have := d.labels.1
  omega

theorem incoming (d : h.Draft) : h.lowExit d.group d.step ↔ h.age d.exitName ≤ k+1 := by
  rw [d.ages.2]
  rfl

end Draft

namespace Sheet

variable {h} {I R : Type} (p : h.Sheet I R)

noncomputable def trial : V I R → h.Terminal
  | .inl i => (p.slot i).input
  | .inr (.inl i) => (p.slot i).exitName
  | .inr (.inr z) => h.supply (p.origin z).val

noncomputable def labels := h.age ∘ p.trial

noncomputable def placeOf : V I R → Row n m
  | .inl i => h.position (.inr (p.slot i)) false
  | .inr (.inl i) => h.position (.inr (p.slot i)) (decide (h.age (p.slot i).exitName = k+1))
  | .inr (.inr z) => h.position (.inl (p.origin z)) false

theorem graded : Graded p.labels k :=
  ⟨fun i => (p.slot i).labels.1,fun i => (p.slot i).labels.2,fun _ => rfl⟩

theorem top (i : I) (e : p.labels (.inl i) = k+1) :
    h.central (p.placeOf (.inl i)) (p.placeOf (.inr (.inl i))) := by
  have u := ((p.slot i).meeting).mpr e
  refine ⟨p.slot i,?_,rfl,?_⟩
  · rw [h.central_band,← (p.slot i).ages.2,u]
  rw [placeOf,decide_eq_true u]

end Sheet
end GMP.Panels.FrozenChart

