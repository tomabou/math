import Rank2.Forest.RowSupply

/-! Extend the main basis with the projected change factors,
earlier representatives and the pairs of predicted rows. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

open Link
variable {q t : Thin.Choice (Fin p)} {V : Supply e q t K}
    {y : Expansion.Columns m p K}

namespace Swing
variable {D : Swing e} {w : Code A (Expansion.Columns m p)}
    {l : Thin.Choice (Line m)} {U : Extended s.I (Line m) l K}


def combine (D : Swing e) (r : Link A e d n) (f : Rates) (j : Design m n p)
    (z : Code A (Duo m)) : Flow A (Extended s.I (Line m)) :=
  f.fill j s.e (Code.get r.old.main) (incoming D r z)

theorem combined {z : Code A (Duo m)} (hr : r.Reads g a M)
    (hc : M.Correct f j g c u h) (hz : Cost g z a (dual D M y) 0 (compareH f j h))
    (hb : D.spent ≤ j.block) :
    Arrives g (combine D r f j z) a (Stretched f j g h M D y)
      (f.feedW j (Fintype.card D.Incoming)) (f.feedH j h) := by
  have hs := hc.start.good
  have hi := hc.start.fits.main
  have ht := D.size
  unfold spent at hb
  refine Rates.filled (by omega) (by simp [Line,width];omega) (by omega)
    (hr.old.main.direct hs.main) (charged hr hc hz) le_rfl hs.reserve.reduced hs.source
    (bounded hr hc hz)

def stretch (D : Swing e) (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (w : Code A (Expansion.Columns m p)) :
    Flow A (Extended s.I (Line m)) :=
  .keep (compare D r f j he w)
    ((RowDirectory.build D).bind fun R => R.extend (r.pull .fst) f j .snd)

def stretchW (f : Rates) (j : Design m n p) (D : Swing e) :=
  compareW f j + f.feedW j (Fintype.card D.Incoming)

def stretchH (f : Rates) (j : Design m n p) (h : ℕ) :=
  max (compareH f j h) (f.feedH j h)

theorem stretched (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hw : Ref g w a y) (hD : D.Valid g c M y)
    (hb : D.spent ≤ j.block) :
    Arrives g (stretch D r f j he w) a (Stretched f j g h M D y)
      (stretchW f j D) (stretchH f j h) := by
  have hd := predicted_pair hr hc he hw hD
  have hR := RowDirectory.built (A:=Both A (Duo m)) g (a,dual D M y) D
  rw [stretchW,compareW,Nat.add_assoc]
  refine Arrives.keep hd.run ((Arrives.bind (b:=f.feedH j h) hR ?_).weaken le_rfl
    (max_le (Nat.zero_le _) le_rfl))
  rintro _ _ ⟨rfl,rfl⟩
  exact combined (hr.pull (Ref.fst ..)) hc ((Ref.snd ..).cost hd.low) hb

abbrev SpaceIndex (s : Lane m p) (l : Thin.Choice (Line m)) :=
  s.I ⊕ Fin l.1

abbrev pivot (s : Lane m p) (l : Thin.Choice (Line m)) : SpaceIndex s l → Line m :=
  Sum.elim s.e l.2

namespace Stretched

omit [DecidableEq K] in
theorem amount (hU : Stretched f j g h M D y l U) : l.1 ≤ e.usage D.Z :=
  hU.bound.trans D.size

omit [DecidableEq K] in
theorem compact (hU : Stretched f j g h M D y l U) :
    Fintype.card (SpaceIndex s l) ≤ 2*m :=
  Epoch.Valid.card_e hU.normal.injective

omit [DecidableEq K] in
theorem small (hU : Stretched f j g h M D y l U) :
    Small g (f.pivots j h) (Matrix.of U) := by
  have hi := hU.compact
  exact (hU.source.small hU.normal
    (show Fintype.card (SpaceIndex s l) ≤ 8*width m by unfold width;omega)
    (by simp [Line,width];omega)).mono (Nat.le_add_left ..)

theorem space (hU : Stretched f j g h M D y l U) (hc : M.Correct f j g c u h) :
    Fintype.card (SpaceIndex s l) ≤ D.spent := by
  rw [Fintype.card_sum,Fintype.card_fin]
  exact Nat.add_le_add hc.start.fits.main hU.amount

end Stretched
end Swing
end Rank2.Forest.Epoch

