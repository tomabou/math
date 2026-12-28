import GMP.Panels.RealPath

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

open Commit UMP.Root

variable {bits : Array Bool} {S : Type} {E : Staged S} {F : Funds S}
variable {i₁ i₂ j₁ j₂ : Commit.Index (numRows n m)}

variable {Z : Positions (Row n m)}

/-- The two realized central names use one slot, possibly different copies. -/
structure Day (Z : Positions (Row n m)) : Prop where
  track : Track P.physical (k+1) (full h.realToken Z)
  meeting : ∃ a b, h.central a b ∧ h.same a (Z (k+1)).1 ∧ h.same b (Z (k+1)).2

theorem day (fit : P.signals bits) (q : P.virtual.Path (k+1))
    (top : h.central (q.pair (k+1)).1 (q.pair (k+1)).2)
    (corridor : Corridor h.namesAt P.physical (k+1) (h.book bits) h.order q.pair (k+1) Z) :
    P.Day Z := by
  obtain ⟨left,right⟩ := corridor.below (k+1) (Nat.succ_pos _) le_rfl
  have ok := q.possible (k+1) le_rfl
  exact ⟨corridor.after,_,_,top,(P.signals_inherit fit (P.virtual_on ok) left).2.1,
    (P.signals_inherit fit (P.virtual_on ok.swap) right).2.1⟩

namespace Day

variable {P} (Y : P.Day Z)
include Y

theorem current {i : ℕ} (bound : i ≤ k+1) :
    P.extant i (Z i).1 ∧ P.extant i (Z i).2 := by
  obtain ⟨l,r⟩ := Y.track.path.level i bound
  have live := Y.track.path.possible i bound
  have on := P.left_on live
  have other := P.left_on live.swap
  change h.rank (h.realToken (Z i).1).row = i at l
  change h.rank (h.realToken (Z i).2).row = i at r
  change P.on (h.realToken (Z i).1).row at on
  change P.on (h.realToken (Z i).2).row at other
  rw [h.real_row] at l r on other
  exact ⟨⟨on,l⟩,⟨other,r⟩⟩

end Day
end Scene

end GMP.Panels.FrozenChart

