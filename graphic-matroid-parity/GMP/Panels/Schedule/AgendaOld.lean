import GMP.Panels.Schedule.Agenda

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

open Ancestry

open GMP.Panels.Cuts

attribute [local irreducible] charts pack

namespace Calendar

variable {h} (P : h.Calendar)


theorem event_node (i : ℕ) : P.valid.forest.node i = cut h.charts i := by
  unfold Setup.Valid.forest
  exact cut_node h.charts i

theorem covered (hi : h.family.keep k i) (x : Node n m) :
    GMP.Panels.Cuts.Covers P.valid.forest (h.CutId i) (h.stamp x) ↔ x ∈ h.members i := by
  rw [GMP.Panels.Cuts.Covers,P.event_node]
  exact h.contains_raw hi x

theorem event_past (f : h.descendants J.val) (z : ℕ) :
    h.CutId f.val ∈ GMP.Panels.Cuts.past P.valid.forest z (P.scheme.ids (h.topID J)) ↔ h.base f.val < z := by
  rw [mem_past,P.event_node,(h.read_cut f.property.1).1]
  exact and_iff_right (P.listed J f)

theorem past_label (lt : i < P.scheme.count)
    (mem : j ∈ GMP.Panels.Cuts.past P.valid.forest u (P.scheme.ids i)) :
    ∃ J : h.Peak, ∃ f : h.descendants J.val,
      i = h.topID J ∧ j = h.CutId f.val ∧ h.base f.val < u := by
  obtain ⟨J,f,rfl,rfl⟩ := P.locate lt (mem_past.mp mem).1
  exact ⟨J,f,rfl,rfl,(P.event_past f u).mp mem⟩

theorem permit_iff (J : h.Peak) (d : ℕ) (x y : Node n m) :
    Allows P.valid.forest (GMP.Panels.Cuts.past P.valid.forest d (P.scheme.ids (h.topID J))) (h.stamp x)
      (h.stamp y) ↔ h.allowed J.val d x y := by
  constructor
  · intro permits f mem lt
    exact (P.covered f.property.1 x).mp
      (permits _ ((P.event_past f d).mpr lt) ((P.covered f.property.1 y).mpr mem))
  intro allowed i pastIn has
  obtain ⟨K,f,same,rfl,earlier⟩ := P.past_label (P.counted J) pastIn
  obtain rfl := h.id_inj same
  exact (P.covered f.property.1 x).mpr (allowed f ((P.covered f.property.1 y).mp has) earlier)

end Calendar

end GMP.Panels.FrozenChart
