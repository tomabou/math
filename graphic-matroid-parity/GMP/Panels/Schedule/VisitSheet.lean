import GMP.Panels.Schedule.Visit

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

theorem index_cases (paired : Corridor.Paired (k+1) Z)
    (c : Fin 2) (i : Fin (k+1)) : ∃ f, Y.sheet.slot f = Y.item c i := by
  by_cases lt : i.val < k
  · exact ⟨.inl (c,⟨i.val,lt⟩),rfl⟩
  have eq : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
  rw [eq]
  refine ⟨.inr (),?_⟩
  have e : c = 0 ∨ c = 1 := by omega
  rcases e with rfl|rfl
  · exact (Y.center_same paired).symm
  rfl

theorem entry_slot (paired : Corridor.Paired (k+1) Z)
    (mem : r ∈ sequenceOf Z (k+1)) :
    (∃ c, r = rowOf Z c 0) ∨ ∃ f, h.unpack r = some (.inr (Y.sheet.slot f)) := by
  obtain ⟨c,i,hi,rfl⟩ := range_iff.mp mem
  cases i with
  | zero => exact .inl ⟨c,rfl⟩
  | succ i =>
    obtain ⟨f,e⟩ := Y.index_cases paired c ⟨i,hi⟩
    right
    exact ⟨f,by rw [e]; exact Y.read c ⟨i,hi⟩⟩

theorem entry_item (paired : Corridor.Paired (k+1) Z)
    (mem : r ∈ sequenceOf Z (k+1)) (read : h.unpack r = some (.inr d)) :
    ∃ f, Y.sheet.slot f = d := by
  rcases Y.entry_slot paired mem with ⟨c,rfl⟩|⟨f,hit⟩
  · rw [Y.source_read] at read; cases read
  exact ⟨f,Sum.inr.inj (Option.some.inj (hit.symm.trans read))⟩

theorem entry_source (paired : Corridor.Paired (k+1) Z) {z : ↥h.roots}
    (mem : r ∈ sequenceOf Z (k+1)) (read : h.unpack r = some (.inl z)) :
    ∃ c, Y.sheet.origin c = z := by
  rcases Y.entry_slot paired mem with ⟨c,rfl⟩|⟨f,hit⟩
  · exact ⟨c,Sum.inl.inj (Option.some.inj ((Y.source_read c).symm.trans read))⟩
  rw [hit] at read
  cases read

end Scene.Day

end GMP.Panels.FrozenChart
