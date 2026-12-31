import Rank2.Internal.Sizing

/-! Uniform work budget for all alignment and closing operations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Growth

variable {α : Type} {m l w t u b : α → ℕ} {ε : ℝ}

theorem row_growth (m : α → ℕ) : Growth m 1 (fun a => m a * 2 + 1) :=
  ((one m).right 2).plus (by norm_num) 1

theorem area_growth (m : α → ℕ) (v : ℕ) : Growth m 2 (fun a => Dense.area (m a) v) :=
  ((row_growth m).mul (((row_growth m).right (v+2)).plus (by norm_num) 2)).lift (by norm_num)

theorem blank_growth (m : α → ℕ) : Growth m 1 (fun a => Book.zeroW (m a)) :=
  ((row_growth m).right (2*(1+2)+2)).add
    ((((row_growth m).right (1+2)).plus (by norm_num) 2).left 2)

theorem reset_growth (m : α → ℕ) :
    Growth m 2 (fun a => frames (m a)*(Book.zeroW (m a)+2)) :=
  ((frame_growth m).mul ((blank_growth m).plus (by norm_num) 2)).lift (by norm_num)

theorem rect_growth (m : α → ℕ) : Growth m 2 (fun a => Book.area (m a) (frames (m a))) := by
  have pm := row_growth m
  have pk := (frame_growth m).right 2
  have pu := pm.mul ((pk.right (6+2)).plus (by norm_num) 2)
  have pv := pk.mul ((pm.right (6+2)).plus (by norm_num) 2)
  exact (pu.lift (by norm_num : (1:ℝ)+1/2 ≤ 2)).add (pv.lift (by norm_num))

theorem dense_growth (hε : 0 < ε) (hw : Growth m (2+ε) w) :
    Growth m (2+ε) (fun a => Book.denseW (m a) (frames (m a)) (w a)) :=
  (((rect_growth m).lift (by linarith)).add hw).add ((area_growth m 9).lift (by linarith))

theorem point_growth (hε : 0 < ε)
    (ht : Growth m (9/4+ε) t) (hu : Growth m (9/4+ε) u) :
    Growth m (9/4+ε) (fun a => Dense.pointW (m a) (t a) (u a)) := by
  have pa v := (area_growth m v).lift (by linarith : (2:ℝ) ≤ 9/4+ε)
  have pd := ((pa 1).add ((pa 2).add ht)).add (pa 9)
  exact (pa 4).add ((((((pa 2).add (pd.add hu)).add ht).add ht).add ht).add (pa 9))

theorem start_growth (hε : 0 < ε)
    (ht : Growth m (9/4+ε) t) (hu : Growth m (9/4+ε) u) :
    Growth m (9/4+ε) (fun a => Storage.startW (m a) (frames (m a)) (t a) (u a)) := by
  have pa := (area_growth m 4).lift (by linarith : (2:ℝ) ≤ 9/4+ε)
  have pb := (reset_growth m).lift (by linarith : (2:ℝ) ≤ 9/4+ε)
  have pm := (one m).lift (by linarith : (1:ℝ) ≤ 9/4+ε)
  exact (pm.right 8).add (((pm.right 3).add (pa.add pb)).add ((point_growth hε ht hu).add pb))

theorem read_growth (m : α → ℕ) : Growth m (1/2) (fun a => Book.readW (frames (m a))) := by
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  exact (((((frame_growth m).right 2).right 52).plus hs 1).plus hs 1).pre hs 42

theorem part_growth (m : α → ℕ) :
    Growth m (1/2) (fun a => Read.partW (Book.readW (frames (m a)))) := by
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  exact ((((read_growth m).plus hs 2).left 7).plus hs 2).left 7

theorem push_growth (m : α → ℕ) :
    Growth m (1+1/2) (fun a => Storage.pushW (m a) (frames (m a))) := by
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  have he : (0:ℝ) ≤ 1+1/2 := by norm_num
  have pr := (read_growth m).plus hs 2
  have pi := (pr.left 2).plus hs 2
  have pv := ((pi.left 2).add (pi.left 1)).plus hs (cap Book.oneRow)
  have pl := (row_growth m).mul (pv.plus hs 2)
  have pn := (((row_growth m).mul pr).plus he 2).left 2
  exact ((((pl.add pn).plus he 2).pre he 3).pre he 2).left 2

theorem turn_growth (hε : 0 < ε) (hl : Growth m (1+ε) l) :
    Growth m (1+1/2+ε) (fun a => Storage.turnW (m a) (frames (m a)) (l a)) := by
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  have he : (0:ℝ) ≤ 1+1/2 := by norm_num
  have pp := part_growth m
  have pc := ((one m).plus (by norm_num) 1).right 6
  have pu := (pp.pre hs 2).plus hs ChartPoly.overhead
  have pf := pc.mul (pu.plus hs 2)
  have pt := (pp.pre hs 3).plus hs (cap View.missed)
  have ps := ((one m).mul (pt.plus hs 1)).plus he 2
  have h : (1:ℝ)+1/2 ≤ 1+1/2+ε := by linarith
  exact (((pf.lift h).add (hl.lift (by linarith))).add (ps.lift h)).add
    (((push_growth m).pre he 1).lift h)

theorem align_growth (hε : 0 < ε) (hl : Growth m (1+ε) l) (hw : Growth m (2+ε) w) :
    Growth m (5/2+ε) (fun a => Storage.costW (m a) (frames (m a)) (l a) (w a)) := by
  have pd := dense_growth hε hw
  have pr := (pd.add ((reset_growth m).lift (by linarith))).left 2
  have pt := (one m).mul (turn_growth hε hl)
  have pu := (div_growth m).mul pr
  exact ((pt.lift (by linarith : (1:ℝ)+(1+1/2+ε) ≤ 5/2+ε)).add
    (pu.lift (by linarith))).add ((pd.plus (by linarith) 2).lift (by linarith))

theorem portrait_growth (m : α → ℕ) : Growth m 1 (fun a => Scene.portraitW (m a)) := by
  have hs : (0:ℝ) ≤ 1 := by norm_num
  have pm := one m
  have pp := (((pm.left 3).plus hs 1).plus hs 2).left 3
  exact (pm.right (Scene.oneW+2)).add (((pm.right 4).plus hs 1).add
    ((pp.plus hs (Read.partW 42)).plus hs (cap Scene.tint)))

theorem closing_growth (m : α → ℕ) : Growth m 2 (fun a => closingW (m a)) := by
  have h : (0:ℝ) ≤ 1 := by norm_num
  have h' : (0:ℝ) ≤ 2 := by norm_num
  have he : (1:ℝ) ≤ 2 := by norm_num
  have pm := one m
  have pp := portrait_growth m
  have pn := pp.pre h 1
  have pl := ((pn.plus h (cap Scene.extract)).pre h 24).plus h (cap (Frag.choose 3))
  have pb := pn.plus h (cap Scene.passes)
  have px := (pn.add pp).plus h (cap Scene.verify)
  have pt := ((pm.left 84).pre h 112).plus h 1
  have pq := ((pt.mul ((px.pre h 2).plus h 1)).lift (by norm_num : (1:ℝ)+1 ≤ 2)).plus h' 2
  have ps := (area_growth m Scene.unitW).plus h' (cap Scene.rotating)
  have pd := (pb.lift he).add ((pq.add (ps.plus h' 3)).pre h' 1)
  exact ((pl.lift he).add ((pd.left 3).add ((pm.right 3).lift he))).add ((pm.right 7).lift he)

theorem total_growth (hε : 0 < ε) (hl : Growth m (1+ε) l) (hw : Growth m (2+ε) w)
    (ht : Growth m (9/4+ε) t) (hu : Growth m (9/4+ε) u) (hb : Growth m (5/2+ε) b) :
    Growth m (5/2+ε) (fun a => combineW (m a) (b a)
      (absoluteW (m a) (frames (m a)) (l a) (w a) (t a) (u a))) := by
  have hs : (0:ℝ) ≤ 5/2+ε := by linarith
  have hp := ((start_growth hε ht hu).lift (by linarith : (9:ℝ)/4+ε ≤ 5/2+ε)).add
    (align_growth hε hl hw)
  have ha := hp.add ((closing_growth m).lift (by linarith))
  exact hb.add (((ha.add (((one m).right 3).lift (by linarith))).pre hs 1).pre hs 1)

end Rank2.Internal.Bridge
