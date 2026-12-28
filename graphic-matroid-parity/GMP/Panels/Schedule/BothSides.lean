import GMP.Panels.Schedule.VisitSheet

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

attribute [local irreducible] charts pack

open Commit

namespace Scene.Day

variable {h} {P : h.Scene} {Z : Positions (Row n m)} (Y : P.Day Z)


theorem same_place (read : h.unpack r = some v) (other : h.unpack w = some v)
    (side : second r = second w) : r = w := by
  have e := (h.unpack_iff.mp read).2
  rw [side,(h.unpack_iff.mp other).2] at e
  exact e.symm

theorem first_side (read : h.unpack r = some v) (low : h.floorLevel v ≤ k) :
    second r = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have eq := (h.unpack_iff.mp read).1 e
  omega

include Y

theorem select_source (c : Fin 2) (read : h.unpack r = some (.inl (Y.sheet.origin c))) :
    r ∈ sequenceOf Z (k+1) := by
  have old : h.unpack (rowOf Z c 0) = some (.inl (Y.sheet.origin c)) := Y.source_read c
  rw [same_place read old ((first_side read (Nat.zero_le _)).trans
    (first_side old (Nat.zero_le _)).symm)]
  exact roots _

theorem select_slot (paired : Corridor.Paired (k+1) Z) (f : Cell k)
    (read : h.unpack r = some (.inr (Y.sheet.slot f))) :
    r ∈ sequenceOf Z (k+1) := by
  have old := Y.pick_read f
  have use (side : second r = second (pick Z f)) : r ∈ sequenceOf Z (k+1) := by
    rw [same_place read old side]
    exact selected _
  rcases f with ⟨c,i⟩|⟨⟩
  · have low : h.floorLevel (.inr (Y.sheet.slot (.inl (c,i)))) ≤ k :=
      ((h.rank_of old).symm.trans (Y.pick_level _)).trans_le i.isLt
    exact use ((first_side read low).trans (first_side old low).symm)
  cases e : second r with
  | true => exact use (e.trans Y.meeting_info.2.1.symm)
  | false =>
    have left : h.unpack (rowOf Z 0 (k+1)) = some (.inr (Y.sheet.slot (.inr ()))) := by
      have q := Y.read 0 (Fin.last k)
      rw [Y.center_same paired] at q
      exact q
    rw [same_place read left (e.trans Y.meeting_info.1.symm)]
    exact range_iff.mpr ⟨0,_,le_rfl,rfl⟩

end Scene.Day

end GMP.Panels.FrozenChart

