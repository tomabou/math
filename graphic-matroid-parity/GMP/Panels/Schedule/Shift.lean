import GMP.Panels.Schedule.Phase
import GMP.Panels.RealFresh
import GMP.Panels.BagMissed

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


variable {L : Ledger} {bits : Array Bool}

theorem shift (x : N.Moment) (ok : N.OK x)
    (file : x.bag.LedgerOK ε L) (fit : (x.bag.view ε).signals bits)
    (free : x.bag.days < Capped.cap n k)
    (p : (x.bag.view ε).virtual.Path (k+1))
    (root : h.central (p.pair (k+1)).1 (p.pair (k+1)).2)
    (Z : Positions (Row n m))
    (r : Corridor h.namesAt (x.bag.view ε).physical (k+1) (h.book bits)
      h.order p.pair (k+1) Z)
    (paired : Corridor.Paired (k+1) Z) :
    ∃ y, Nonempty (Controller.Next (N.phase P x ok) y (p.pair (k+1)).1 (p.pair (k+1)).2
      (h.folder ε L) (h.book bits) r.after.path Z) := by
  let Y := (x.bag.view ε).day fit p root r
  obtain ⟨i,valid,same,move⟩ := N.moves _ _ ok.valid ok.bound free Z Y paired
  let B := x.bag.next Y
  let y : N.Moment := ⟨B,i,B.revised ε x.dates⟩
  have good : N.OK y := ⟨valid,x.bag.bounded_next Y ok.bound,B.revised_in_time ε _⟩
  refine ⟨y,⟨⟨good,?_,x.bag.missed Y fit p r,?_,?_,?_,x.bag.advance Y,x.bag.roots Y,
    fun a _ => x.bag.survival Y a,same,Y.survey fit (x.bag.supported ε),file.admitted,
    Y.fresh fit,P.booking Y paired file ok.timed bits,?_⟩⟩⟩
  · exact ⟨ok,good,Z,Y,paired,rfl,rfl⟩
  · exact fun _ _ => x.bag.old Y.relabel.1
  · exact (B.guards ε).mate
  · exact fun _ _ e => e
  intro U t₀ V t₁ before after u tied acc f v c removed effect
  have stored := P.refresh Y paired file ok.timed fit before after c effect.layout
    effect.siblings effect.access
  refine ⟨stored,?_,?_⟩
  · intro a old
    exact ((B.view ε).keeps a).trans (P.unbarred Y paired file ok.timed bits before after
      (((x.bag.view ε).keeps a).mp old))
  · obtain ⟨ref,accurate⟩ := P.erase Y paired file ok.timed before after tied acc f effect
    obtain ⟨_,q,_,rfl,_,flags⟩ := stored
    exact move _ _ ref accurate flags

end Numeric

end GMP.Panels.FrozenChart
