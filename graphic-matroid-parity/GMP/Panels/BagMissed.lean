import GMP.Panels.BagAdvance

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

namespace Bag

variable {h} (B : h.Bag)

variable {ε : Bool} {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

theorem omitted (i : Scene.Day.Cell k) {r : Row n m}
    (same : h.same r (Scene.Day.pick Z i)) : ¬(B.next Y).sense ε r := by
  intro enabled
  have e := ((B.view ε).peers_mem (B.next_live Y enabled)).mpr ⟨same,Y.pick_live i⟩
  have level := Y.pick_level i
  have pos := ((B.view ε).peers_rank e).symm.trans level
  obtain ⟨d,read⟩ := h.unpack_draft (r := r) (by omega)
  obtain ⟨_,group,step⟩ := h.same_drafts same read (Y.pick_read i)
  have bound := B.slot_upper Y.relabel.1 i
  rw [group,step] at bound
  exact (Nat.not_lt_of_le bound) ((((B.next Y).at_draft read).mp enabled).1)

theorem centre_missed (same : h.same r (Z (k+1)).2) :
    ¬((B.next Y).view ε).virtual.Possible r w :=
  fun live => B.omitted Y (.inr ()) same (((B.next Y).view ε).virtual_on live)

theorem missed {E : Array Bool} (fit : (B.view ε).signals E)
    (U : (B.view ε).virtual.Path (k+1))
    (through : Commit.Corridor h.namesAt (B.view ε).physical (k+1)
      (h.book E) h.order U.pair (k+1) Z) :
    ¬((B.next Y).view ε).virtual.Possible (U.pair (k+1)).1 (U.pair (k+1)).2 := by
  have live := (B.view ε).virtual_on (U.possible (k+1) le_rfl).swap
  have selected := (through.below _ (Nat.succ_pos _) le_rfl).2
  have same := ((B.view ε).signals_inherit fit live selected).2.1
  exact fun possible => B.centre_missed Y same possible.swap

end Bag
end GMP.Panels.FrozenChart

