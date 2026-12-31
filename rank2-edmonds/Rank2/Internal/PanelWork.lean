import Rank2.Internal.Density

/-! Quadratic construction overhead, Boolean products, and the
one expansion-dependent materialization at the end. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Growth BoolMM
open Bridge (frames frame_growth reset_growth area_growth)

variable {α : Type} {m w t u : α → ℕ} {s ε : ℝ}

theorem area (m : α → ℕ) (v : ℕ) :
    Growth m 2 (fun a => collectW (m a) v) :=
  ((one m).mul (((one m).right (v+2)).plus (by norm_num) 2)).lift (by norm_num)

theorem pairs (m : α → ℕ) : Growth m 2 (fun a => m a * m a) :=
  ((one m).mul (one m)).lift (by norm_num)

theorem table_growth (m : α → ℕ) (v : ℕ) :
    Growth m 2 (fun a => Scout.threeW (m a) v) :=
  ((area m v).add (area m v)).add (area m v)

theorem seek_growth (hs : 2 ≤ s) (v : ℕ) (hw : Growth m s w) :
    Growth m s (fun a => Scout.seekW (m a) v (w a)) := by
  have hc := ((pairs m).right 11).add
    ((((one m).right 11).plus (by norm_num) 4).lift (by norm_num))
  exact ((table_growth m v).lift hs).add (hw.add (hc.lift hs))

theorem probe_growth (hs : 2 ≤ s) (v : ℕ) (hw : Growth m s w) :
    Growth m s (fun a => Scout.probeW (m a) v (w a)) :=
  (((table_growth m v).add (((pairs m).left 2).right (v+2))).lift hs).add hw

namespace Panel

theorem initial_growth (hs : 2 ≤ s) (hw : Growth m s w) :
    Growth m s (fun a => initialW (m a) (w a)) := by
  have ht : 0 ≤ s := by linarith
  have pp := ((pairs m).right (time+1)).lift hs
  have pr := pp.plus ht 4
  have ps := seek_growth hs time hw
  have po := ps.add ((ps.plus ht (1+128)).pre ht 1)
  have pi := ((pp.add po).pre ht 1).pre ht fee
  exact pp.add (pr.add ((pr.add (pi.pre ht 1)).pre ht 1))

theorem scan_growth (hs : 2 ≤ s) (hw : Growth m s w) :
    Growth m s (fun a => scanW (m a) (w a)) := by
  have ht : 0 ≤ s := by linarith
  exact (((probe_growth hs time hw).plus ht 2).left (Fintype.card Part)).plus ht
    (Fintype.card Part*3+4)

theorem rectangle_growth (m : α → ℕ) :
    Growth m 2 (fun a => bestW (m a) (m a) + cornerW (m a)) := by
  have pm := one m
  have hl : (0:ℝ) ≤ 1 := by norm_num
  have hu := ((pm.right (fee+4+1)).plus hl 1).lift (by norm_num : (1:ℝ) ≤ 2)
  have pi := ((((pm.right (time+2)).plus hl 1).plus hl 2).pre hl (fee+4)).plus hl 2
  have hb := hu.add ((pm.mul pi).lift (by norm_num))
  have hc := ((pairs m).right (time+1)).add
    (((pm.right (time+1)).plus hl 72).lift (by norm_num))
  exact hb.add hc

theorem finish_growth (hs : 2 ≤ s) (hw : Growth m s w) :
    Growth m s (fun a => finishW (m a) (w a)) := by
  have ht : 0 ≤ s := by linarith
  have ps := seek_growth hs time hw
  have pl := ps.add ((ps.add (((rectangle_growth m).lift hs).pre ht 1)).pre ht 1)
  exact (((pairs m).right (time+1)).lift hs).add
    ((scan_growth hs hw).add (pl.pre ht 1))

theorem schedule_growth (m : α → ℕ) : Growth m 2 (fun a => scheduleW (m a)) := by
  have hl : (0:ℝ) ≤ 1 := by norm_num
  have pm := one m
  have pt := (((pm.left 9).plus hl 3).lift (by norm_num : (1:ℝ) ≤ 2)).add
    ((pm.mul ((pm.left 26).plus hl 8)).lift (by norm_num))
  exact ((area m time).pre (by norm_num) 19).add pt

theorem plans_growth (m : α → ℕ) : Growth m 2 (fun a => plansW (m a)) := by
  have hl : (0:ℝ) ≤ 2 := by norm_num
  have ps := (((schedule_growth m).plus hl 2).left (Fintype.card Key)).pre hl
    (Fintype.card Tag*(19+2))
  exact ps.add (((((one m).right (2+2)).plus (by norm_num) 2).left 2).lift (by norm_num))

end Panel

namespace Board

theorem begin_growth (m : α → ℕ) :
    Growth m 2 (fun a => beginW (m a) (frames (m a))) := by
  have pm := (one m).lift (by norm_num : (1:ℝ) ≤ 2)
  have po := (pm.right 3).add ((area_growth m 4).add (reset_growth m))
  exact (((pm.right 8).pre (by norm_num) 16).add (Panel.plans_growth m)).add (po.left 2)

theorem fill_growth (m : α → ℕ) :
    Growth m (5/2) (fun a => fillW (m a) (frames (m a))) := by
  have pn := norm_growth (access_growth m)
  have pp := (one m).mul (pn.plus (by norm_num) 2)
  have pu := (one m).mul (pp.plus (by norm_num) 2)
  exact (pu.lift (by norm_num : (1:ℝ)+(1+1/2) ≤ 5/2)).pre (by norm_num) 2

theorem assemble_growth (m : α → ℕ) : Growth m 2 (fun a => assembleW (m a)) := by
  have pl := (one m).right 2
  have pm := (one m).lift (by norm_num : (1:ℝ) ≤ 2)
  have pt := (pl.mul ((pl.right (8+2)).plus (by norm_num) 2)).lift (by norm_num : (1:ℝ)+1 ≤ 2)
  have ph := (area m (Reads.normW 34)).pre (by norm_num) 16
  exact (area m RootCell.fee).add (((pm.right 48).add ph).add ((pm.right 40).add pt))

end Board
end Rank2.Internal.Star
