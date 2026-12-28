import GMP.Panels.Schedule.Released
import GMP.Panels.ForcedReach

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

open Commit

variable {ε : Bool} {Z : Positions (Row n m)} {B : h.Bag} (Y : (B.view ε).Day Z)
  {L : Ledger} {bits : Array Bool} {d : Dates} {t₀ t₁ : Timing} {U V : Finset ℕ}


variable {u v : Front (Row n m)} {c : Book}

theorem erase (paired : Corridor.Paired (k+1) Z) (file : B.LedgerOK ε L)
    (init : B.InTime ε d)
    (earlier : Timing.Present P.scheme P.ranks d U t₀)
    (later : Timing.Present P.scheme P.ranks ((B.next Y).revised ε d) V t₁)
    (tied : (B.view ε).initial.Refines u) (acc : (B.view ε).virtual.Accurate u)
    (m : Board.Footprints (B.copies ε) Y.track.path u)
    (effect : Changes m (h.book bits) c
      (barred h.lists h.order P.ranks (h.folder ε L) (h.book bits) (sequenceOf Z (k+1)) t₀ t₁) v) :
    ((B.next Y).view ε).initial.Refines v ∧ ((B.next Y).view ε).virtual.Accurate v := by
  have ok (r : Row n _) (old : (B.view ε).initial.keep r = true) :
      ((B.next Y).view ε).initial.keep r = true ↔
        r ∉ barred h.lists h.order P.ranks (h.folder ε L) (h.book bits)
          (sequenceOf Z (k+1)) t₀ t₁ := by
    rw [Scene.keeps]
    exact P.unbarred Y paired file init bits earlier later ((B.view ε).keeps r |>.mp old)
  have erasure : Board.Erasure (B.advance Y) m v := by
    refine ⟨effect.tint,?_,B.roots Y⟩
    intro r
    rw [effect.kept]
    apply and_congr_right
    intro active
    exact and_congr_left' (((B.survival Y r).trans (ok _ (tied.kept r active))).symm)
  constructor
  · constructor
    · intro r live
      obtain ⟨old,kept,_⟩ := (effect.kept r).mp live
      exact (ok r (tied.kept r old)).mpr kept
    intro r s e
    rw [effect.tint]
    exact tied.same _ _ e
  apply erasure.accurate acc (((B.view ε).grouped (B.supported ε)).coarser tied)
    ((B.next Y).copies ε).toRestriction
  · exact fun _ _ => B.old Y.relabel.1
  intro a b forced i j reach
  obtain ⟨left,right⟩ := ((B.next Y).guards ε).mate a b forced i j reach
  exact ⟨fun e => tied.same _ _ (left e),fun e => tied.same _ _ (right e)⟩

end Calendar

end GMP.Panels.FrozenChart
