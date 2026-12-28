import GMP.Panels.Schedule.Eligible
import GMP.Panels.Paired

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


theorem range_iff : r ∈ sequenceOf Z (k+1) ↔
    ∃ c : Fin 2, ∃ i ≤ k+1, rowOf Z c i = r := by
  simp only [sequenceOf,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,li,rfl⟩
    unfold slots
    split
    · exact ⟨0,i/2,by omega,rfl⟩
    exact ⟨1,i/2,by omega,rfl⟩
  rintro ⟨c,i,li,rfl⟩
  rw [rowOf]
  split
  · exact ⟨2*i,by omega,by simp [slots]⟩
  refine ⟨2*i+1,by omega,?_⟩
  rw [slots,ite_eq_right (by omega),show (2*i+1)/2 = i by omega]

theorem selected (i : Cell k) : pick Z i ∈ sequenceOf Z (k+1) :=
  range_iff.mpr ⟨_,_,(stepOf i).2.isLt,rfl⟩

theorem roots (c : Fin 2) : rowOf Z c 0 ∈ sequenceOf Z (k+1) :=
  range_iff.mpr ⟨c,0,Nat.zero_le _,rfl⟩

include Y

theorem center_same (paired : Corridor.Paired (k+1) Z) :
    Y.item 0 (Fin.last k) = Y.item 1 (Fin.last k) := by
  have l := (h.unpack_iff.mp (Y.read 0 (Fin.last k))).2
  have r := (h.unpack_iff.mp (Y.read 1 (Fin.last k))).2
  have a := congrArg Fin.val l
  have b := congrArg Fin.val r
  change (h.position _ (second (Z (k+1)).1) : Row n m).val = (Z (k+1)).1.val at a
  change (h.position _ (second (Z (k+1)).2) : Row n m).val = (Z (k+1)).2.val at b
  rw [Y.meeting_info.1,paired (Nat.succ_pos _),← b,Y.meeting_info.2.1] at a
  simp only [position,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Nat.add_sub_cancel] at a
  exact Sum.inr.inj (h.injective_slot (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) a))

end Scene.Day

end GMP.Panels.FrozenChart

