import GMP.Panels.RealDisjoint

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

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

open Commit

namespace Day

variable {P} {bits : Array Bool} {Z : Positions (Row n m)} (Y : P.Day Z)
include Y

theorem slots_apart (early : i < j) (last : j < 2*(k+1+1)) :
    ¬ h.same (slots Z i) (slots Z j) := by
  intro eq
  have hi := (Y.slot_on (i := i) (by omega)).2
  have hj := (Y.slot_on last).2
  have same : i/2 = j/2 := hi.symm.trans ((h.same_level eq).trans hj)
  have a : i%2 = 0 := by omega
  have b : j%2 ≠ 0 := by omega
  rw [slots,slots,ite_eq_left a,ite_eq_right b,same] at eq
  exact Y.at_rank (by omega) eq

theorem fresh (fit : P.signals bits) : Fresh (h.book bits) h.order (sequenceOf Z (k+1)) := by
  refine ⟨fun r mem => (fit r).mpr (Y.available mem),?_⟩
  rw [sequenceOf,List.pairwise_map]
  apply List.pairwise_lt_range.imp_of_mem
  intro i j _ mj e
  rw [h.zone_iff]
  exact Y.slots_apart e (List.mem_range.mp mj)

end Day
end Scene

end GMP.Panels.FrozenChart

