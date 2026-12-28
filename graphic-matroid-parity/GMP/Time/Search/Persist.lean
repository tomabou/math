import GMP.Time.Search.LastDay

/-!
# What can be read from the preceding archive

Old labels retain their projected paths, levels, and first roots.
Old positions retain both cursor coordinates. A pair in one old
block never becomes separated. In addition one can carry any valid
two-unit dictionary through the partial round without altering old
labelled entries.
-/

namespace GMP.Search.FinalRound.Edits

open GMP.Graphic UMP.HI Names Ordered.Input Change

variable {n m k i j : ℕ} {x y : Node n m}
    {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
    {t u w : State (Node n m) Bit} {M : Node n m → Node n m → Bit}
    {p : Node n m → Physical.Code (Node n m)}

variable (e : Edits A s k u t)
include e

theorem labeled (h : u.labeled x = true) : t.labeled x = true := by
  induction e with
  | refl => exact h
  | add _ ok act ih => exact (act.diagram ok).mono _ ih

theorem origin (h : u.labeled x = true) : (t.path x).head? = (u.path x).head? := by
  induction e with
  | refl => rfl
  | add old ok act ih => exact (act.prior ok (old.labeled h)).1.trans ih

theorem height (h : u.labeled x = true) :
    (config A s).height t x = (config A s).height u x := by
  induction e with
  | refl => rfl
  | add old ok act ih => exact (act.prior ok (old.labeled h)).2.trans ih

theorem projected (h : u.labeled x = true) :
    Routes.project (t.path x) = Routes.project (u.path x) := by
  induction e with
  | refl => rfl
  | add old ok act ih => exact ((act.diagram ok).keep _ (old.labeled h)).trans ih

theorem slot (h : u.vl.read i j = some x) : t.vl.read i j = some x := by
  induction e with
  | refl => exact h
  | add _ ok act ih =>
    rw [(act.roster ok).positions]
    exact VL.copy ih

theorem block (h : u.block x = u.block y) : t.block x = t.block y := by
  induction e with
  | refl => exact h
  | add _ ok act ih =>
    obtain ⟨_,l⟩ := act.lump ok
    exact (Cuts.Transfer.actual act ok l).hold ih

theorem carry (chart : Physical.Chart (config A s) M u p) :
    ∃ g, Physical.Advances (config A s) M u t p g := by
  induction e with
  | refl => exact ⟨_,chart,fun _ _ => rfl,fun _ h => h⟩
  | add _ _ act ih =>
    obtain ⟨_,a⟩ := ih
    cases act with
    | discover h both => exact ⟨_,a.trans (h.advance a.chart both)⟩
    | reuse => exact ⟨_,a.trans (Physical.reuse a.chart _ _ _ _)⟩
    | insert scan found arm =>
      exact ⟨_,a.trans ((Physical.arm (bank _ _) scan found arm).advance a.chart)⟩

end GMP.Search.FinalRound.Edits
