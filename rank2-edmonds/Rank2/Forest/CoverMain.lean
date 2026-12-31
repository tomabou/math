import Rank2.Forest.SpliceMain

/-! Reuse and refresh the frames from the single-request pass.
Only cells selected by these refreshed frames are stored. -/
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


theorem expense_le (single : Bool) {m w n l o k J b v : ℕ}
    (hn : n ≤ b) (hl : l ≤ v) (ho : o ≤ v) (hk : k ≤ v) (hj : J ≤ v) :
    Curtain.expense single m n l o w k J ≤ Curtain.expense single m b v v w v v := by
  cases single
  · exact le_rfl
  simp only [Curtain.expense,ite_true]
  unfold Renovate.fee ColumnSheet.price Canvas.updatedCost Canvas.patchW Canvas.bill Canvas.cellCost Canvas.total Canvas.newCells
  gcongr

theorem peak_le {P : Polynomial ℕ} {m h t l o J b : ℕ}
    (hl : l ≤ b) (ho : o ≤ b) (hj : J ≤ b) :
    Curtain.peak P m l o J h t ≤ Curtain.peak P m b b b h t := by
  unfold Curtain.peak Renovate.ceiling Canvas.cellPeak
  dsimp
  gcongr
  apply eval_mono
  gcongr

def coreMap (r : Link A e d n) : Code A (Mat (Line m) (Line e.size)) :=
  .seq (.seq r.factor .snd) .fst

def patch (D : Swing e) (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (l : Thin.Choice (Line m))
    (z : Code A (Extended s.I (Line m) l)) :
    Flow A (fun v : Curtain D.Z (pivot s l) => v.wire) :=
  Curtain.renew j.single s.cover r.old.cloth (D.share l)
    (Code.get r.old.main) (Code.get z)
    (Code.get (coreMap r)) (Code.get (wMap r)) (r.task f j he).core

def patchW (f : Rates) (j : Design m n p) (D : Swing e) :=
  let v := e.usage D.Z
  Curtain.expense j.single m j.block v v (f.charge j) v v

def patchH (f : Rates) (j : Design m n p) (h : ℕ) :=
  Curtain.peak f.frameP m j.block j.block j.block (f.pivots j h) (f.front j h)

theorem patched {z : Code A (Extended s.I (Line m) l)}
    (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hD : D.Valid g c M y)
    (hU : Stretched f j g h M D y l U) (hz : Ref g z a U) (hb : D.spent ≤ j.block) :
    Arrives g (D.patch r f j he l z) a
      (fun v x => Curtain.Holds j.single v g x (Matrix.of U) M.mid (f.pivots j h))
      (patchW f j D) (patchH f j h) := by
  have hs := hc.start.good
  have ht := f.table_pivots j h
  have hug := hc.profile.low.trans ((f.h_table j h).trans ht)
  have hl : Small g (f.tableH j h) (Matrix.of M.factor.2.1) := hc.motion.bounded.2.1
  have hw : Small g (f.tableH j h) (Matrix.of M.factor.2.2.1) := hc.motion.bounded.2.2.1
  have hm : M.mid = M.C + Matrix.of M.factor.2.1 * Matrix.of M.factor.2.2.1 := by
    rw [hc.motion.applied.core]
    rfl
  have hf := (hr.opened hc he).core
  have hx := (hD.paid hc).safe
  have hV := Curtain.renewed (r := D.share l) f.turn hs.cloth hr.old.cloth.meets
    hs.reserve.reduced.injective hug hU.compact (hr.old.main.direct hs.main)
    (hz.direct hU.small) hU.modified (hD.bond hc) hs.safe.canonical hx.canonical
    hx.prepared.valid.live (hr.factor.right.left.direct (hl.mono ht))
    (hr.factor.right.right.left.direct (hw.mono ht)) hf hm (hc.current.core.mono ht)
  have hB : e.usage D.Z ≤ j.block := (Nat.le_add_left ..).trans hb
  have hs' := hU.space hc
  have hG := D.extraHeight
  have hJ : Fintype.card (Line e.size) ≤ e.usage D.Z :=
    (measure e).le.trans (by unfold Departure.usage;omega)
  have hL : Fintype.card (Fin l.1) ≤ e.usage D.Z := by simpa using hU.amount
  exact hV.weaken (expense_le _ (hs'.trans hb) hL hG D.extraCols hJ)
    (peak_le (hL.trans hB) (hG.trans hB) (hJ.trans hB))

end Swing
end Rank2.Forest.Epoch

