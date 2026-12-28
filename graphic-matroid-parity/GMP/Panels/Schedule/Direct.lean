import GMP.Panels.Schedule.Tags
import GMP.Panels.RealFresh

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

include Y

theorem unique_rows : (sequenceOf Z (k+1)).Nodup := by
  rw [List.Nodup,sequenceOf,List.pairwise_map]
  apply List.pairwise_lt_range.imp_of_mem
  intro i j _ mj early eq
  exact Y.slots_apart early (List.mem_range.mp mj) (congrArg h.chief eq)

theorem unique_tag {u : Fin m} (mr : r ∈ sequenceOf Z (k+1))
    (mw : w ∈ sequenceOf Z (k+1)) (left : h.tag r = u.val) (right : h.tag w = u.val) :
    r = w := by
  obtain ⟨d,read,side,p,grp,rfl⟩ :=
    (h.tag_iff (P.issued r (Y.available mr)) u).mp left
  obtain ⟨e,other,low,q,g,eq⟩ :=
    (h.tag_iff (P.issued w (Y.available mw)) p.val).mp right
  apply Fin.ext
  rw [h.tag_pos read side grp,h.tag_pos other low g,eq]

theorem primary (paired : Corridor.Paired (k+1) Z) (i : Cell k) :
    ∃ r ∈ sequenceOf Z (k+1), h.unpack r = some (.inr (Y.sheet.slot i)) ∧
      second r = false := by
  cases i with
  | inl i =>
    have read := Y.pick_read (.inl i)
    refine ⟨_,selected _,read,?_⟩
    cases eq : second (pick Z (.inl i)) with
    | false => rfl
    | true =>
      have big := (h.central_left (h.central_of read eq)).2.2.2.1
      rw [Y.pick_level] at big
      change i.2.val+1 = k+1 at big
      omega
  | inr _ =>
    have mem : (Z (k+1)).1 ∈ sequenceOf Z (k+1) :=
      range_iff.mpr ⟨0,k+1,le_rfl,rfl⟩
    refine ⟨_,mem,?_,Y.meeting_info.1⟩
    exact (Y.read 0 (Fin.last k)).trans (by rw [Y.center_same paired]; rfl)

theorem tagged (paired : Corridor.Paired (k+1) Z) (u : Fin m) :
    (∃ r ∈ sequenceOf Z (k+1), h.tag r = u.val) ↔
      ∃ p : h.Loose, p.val = u ∧ ∃ i, (Y.sheet.slot i).group = .inr p := by
  constructor
  · rintro ⟨r,mem,eq⟩
    obtain ⟨d,read,_,p,g,rfl⟩ := (h.tag_iff (P.issued r (Y.available mem)) u).mp eq
    obtain ⟨i,f⟩ := Y.entry_item paired mem read
    exact ⟨p,rfl,i,f ▸ g⟩
  rintro ⟨p,rfl,i,g⟩
  obtain ⟨r,mem,read,side⟩ := Y.primary paired i
  exact ⟨r,mem,(h.tag_iff (P.issued r (Y.available mem)) _).mpr ⟨_,read,side,p,g,rfl⟩⟩

end Scene.Day

end GMP.Panels.FrozenChart
