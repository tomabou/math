import GMP.Panels.Schedule.Driver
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

attribute [local irreducible] charts pack

open Commit

open Colors Dispatch Stack

namespace Numeric

variable {h} {ε : Bool} {S : Type} {D : Dispatch.Service S} (N : h.Numeric ε D)
  (P : h.Calendar)


noncomputable def phase (x : N.Moment) (ok : N.OK x) :
    (N.driver P).Phase x where
  copies := x.bag.copies ε
  grouped := (x.bag.view ε).grouped (x.bag.supported ε)
  level := N.level _ _ ok.valid
  bases _ low _ := h.real_low low
  plateau := by
    intro j b fit
    obtain ⟨L,bits,rfl,rfl,_,_⟩ := fit
    refine ⟨h.partition bits,?_⟩
    intro r
    change ((h.book bits).info r.val).level = (N.catalog x.bag x.index).level r
    rw [N.level _ _ ok.valid,h.book_info,rank]
  reads := by
    intro j b layout u ref acc q root
    obtain ⟨L,bits,rfl,rfl,_,signals⟩ := layout
    exact (x.bag.view ε).readsPath (N.reads _ _ ok.valid ok.bound u ref acc)
      (x.bag.permission ε) (x.bag.aligned_view ε) signals q root

theorem inherited (x : N.Moment) (q : Traces (numRows n m)) (y : N.Moment)
    (ok : N.turn x q y) :
    N.OK x ∧ N.OK y ∧ ∃ p : (x.bag.view ε).physical.Path (k+1),
      Nonempty (Board.Advance p (y.bag.view ε).physical) := by
  obtain ⟨old,new,Z,Y,_,_,eq⟩ := ok
  rw [eq]
  exact ⟨old,new,_,⟨x.bag.advance Y⟩⟩

end Numeric

end GMP.Panels.FrozenChart

