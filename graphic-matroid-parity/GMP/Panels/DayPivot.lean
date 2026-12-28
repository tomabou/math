import GMP.Panels.DayRows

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

open Residue

theorem sections : Residue.sections P.A (h.highAt Z) (h.lowAt Z) := by
  intro f
  obtain ⟨a,b⟩ := Y.current (i := f.val+1) f.isLt
  obtain ⟨l,r⟩ := Y.current (i := f.val) f.isLt.le
  have good := Y.track.minor f.val f.isLt
  simp only [UMP.Root.Cross,Commit.full,both,
    P.pair_contact a l,P.pair_contact a r,P.pair_contact b l,P.pair_contact b r] at good
  exact good

theorem regular : (P.A.submatrix (h.played Z) (h.played Z)).det ≠ 0 :=
  Y.bands.regular.mpr Y.sections

theorem pivot (lim : i < k+1) {e f : h.Badge} (live : P.extant (i+1) e.row)
    (next : P.extant i f.row) :
    Residue.after P.A (h.played Z) (h.upperPort e) (h.lowerPort f) =
      (Y.track.path.pivot i lim).update (P.physical.A e) f := by
  obtain ⟨a,b⟩ := Y.current (i := i+1) lim
  obtain ⟨l,r⟩ := Y.current (i := i) lim.le
  have hi : P.extant (i+1) (h.realToken (Z (i+1)).1).row := Y.upper 0 lim
  have hj : P.extant (i+1) (h.realToken (Z (i+1)).2).row := Y.upper 1 lim
  have lo : P.extant i (h.realToken (Z i).1).row := Y.upper 0 lim.le
  have lj : P.extant i (h.realToken (Z i).2).row := Y.upper 1 lim.le
  exact Y.bands.pivot (d := ⟨i,lim⟩) Y.sections ((h.lower_age _ _).trans next.2)
    _ _ (P.adjacent hi next) (P.adjacent hj next)
    (P.pair_contact a l) (P.pair_contact b l) (P.pair_contact a r) (P.pair_contact b r)
    _ (P.adjacent live next) (P.adjacent live lo) (P.adjacent live lj)

end Day
end Scene

end GMP.Panels.FrozenChart

