import GMP.Panels.DayPivot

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

/-- A positional day is a single simultaneous Schur update on surviving rows. -/
def advance (Q : h.Scene) (keep : ∀ r, Q.on r → P.on r)
    (spent : ∀ r, Q.on r → h.rank r = 0 → r ≠ (Z 0).1 ∧ r ≠ (Z 0).2)
    (update : Q.A = Residue.after P.A (h.played Z)) : Board.Advance Y.track.path Q.physical where
  levels := rfl
  height e := h.rank_bound e.row
  survives e := Q.on e.row
  old e _ src :=
    (P.source_iff _).mpr ⟨keep _ ((Q.source_iff _).mp src).1,((Q.source_iff _).mp src).2⟩
  unused e low src := by
    obtain ⟨a,b⟩ := spent e.row ((Q.source_iff _).mp src).1 low
    exact ⟨fun eq => a ((congrArg Badge.row eq).trans (h.real_row _)),
      fun eq => b ((congrArg Badge.row eq).trans (h.real_row _))⟩
  permitted _ _ nz := ⟨(Q.focus nz).1,(Q.focus nz).2.1⟩
  action i lim e f live next up down := by
    rw [Q.adjacent (i := i) ⟨live,up⟩ ⟨next,down⟩,update]
    exact Y.pivot lim ⟨keep _ live,up⟩ ⟨keep _ next,down⟩

end Day
end Scene

end GMP.Panels.FrozenChart

