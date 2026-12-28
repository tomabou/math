import GMP.Panels.Schedule.DirectStep
import GMP.Panels.Schedule.Playback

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

namespace Bag

variable {h} (B : h.Bag)

variable {ε : Bool} {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

open Scene.Day

open Commit

variable {L : Ledger} {bits : Array Bool}


open Stack GMP.Shell.Tape
open scoped symmDiff

noncomputable def interim : Mask := GMP.mask (s ∆ B.directs)

theorem played (paired : Corridor.Paired (k+1) Z) :
    applyPath h.pack.1.2.1 B.interim (trace Z (k+1+1)) = (B.next Y).interim := by
  apply eq_mask
  · rw [applyPath_size,interim,GMP.size_mask]
  intro u
  rw [play_sequence,interim,
    h.play_tag (GMP.size_mask _) Y.unique_rows
      (fun _ mr _ mw => Y.unique_tag (u := u) mr mw),flag_mask]
  split
  · next hit =>
    obtain ⟨fresh,early⟩ := (B.direct_gain Y paired u).mp hit
    simp [mem_symmDiff,fresh,early]
  next miss =>
    have same : u ∈ B.directs ↔ u ∈ (B.next Y).directs :=
      ⟨fun mem => B.directs_mono Y mem,fun mem => of_not_not
        (fun absent => miss ((B.direct_gain Y paired u).mpr ⟨mem,absent⟩))⟩
    simp only [mem_symmDiff,same]

end Bag

end GMP.Panels.FrozenChart

