import Rank2.Internal.AtCenter
import Rank2.Internal.Work

/-! Number of protected predicates and work of one growth step. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Growth
open Bridge (frames frame_growth read_growth push_growth dense_growth reset_growth)

theorem radar_card (m : ℕ) :
    Radar.size m = 2*(Fintype.card Corners+
      (Fintype.card Key*m+(2*m+m)))*Fintype.card Flash.Mark + 3 := by
  rw [Radar.size,Online.Numbered.size_card]
  simp only [Radar.Sample,Query,Labels,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option,Fintype.card_bool,Fintype.card_fin]

variable {α : Type} {m w u : α → ℕ} {ε : ℝ}

theorem radar_growth (m : α → ℕ) : Growth m 1 (fun a => Radar.size (m a)) := by
  simp only [radar_card]
  have pm := one m
  have pn := (pm.left (Fintype.card Key)).add ((pm.left 2).add pm)
  exact (((pn.pre (by norm_num) (Fintype.card Corners)).left 2).right
    (Fintype.card Flash.Mark)).plus (by norm_num) 3

theorem access_growth (m : α → ℕ) :
    Growth m (1/2) (fun a => Board.readW (frames (m a))) := by
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  exact ((((read_growth m).plus hs 2).left 2).plus hs 2).left 2

theorem norm_growth (hw : Growth m (1/2) w) :
    Growth m (1/2) (fun a => Reads.normW (w a)) :=
  ((hw.add hw).add (hw.add hw)).plus (by norm_num) (cap Boxes.norm)

theorem checks_growth (hw : Growth m (1/2) w) :
    Growth m (1/2) (fun a => Reads.time (w a)) :=
  ((hw.add hw).add (hw.add hw)).plus (by norm_num) Reads.fee

theorem cover {s : ℝ} (hw : Growth m s w) (hu : Growth m s u) :
    Growth m s (fun a => max (w a) (u a)) :=
  (hw.add hu).mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem radar_fee_growth (hw : Growth m (1/2) w) :
    Growth m (1/2) (fun a => Radar.fee (w a)) := by
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  have pr := (((hw.add hw).pre hs 17).pre hs 17).plus hs Radar.baseCap
  have pb := (((((norm_growth hw).plus hs 4).plus hs 2).left 10).plus hs 2).left 10
  have pi := ((((((hw.add hw).add (hw.add hw)).pre hs 17).plus hs (cap Radar.guide)).pre hs 17).add pb).plus hs Radar.probeCap
  exact cover pr pi

theorem turn_growth (hε : 0 < ε) (hw : Growth m (1+ε) w) :
    Growth m (1+1/2+ε) (fun a => Board.turnW (m a) (frames (m a)) (w a)) := by
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  have ht : (0:ℝ) ≤ 1+1/2 := by norm_num
  have hu : (0:ℝ) ≤ 1+1/2+ε := by linarith
  have hl : (1:ℝ)+1/2 ≤ 1+1/2+ε := by linarith
  have lh : (1:ℝ)/2 ≤ 1+1/2+ε := by linarith
  have pc := access_growth m
  have pn := checks_growth (norm_growth pc)
  have pe := (((one m).plus (by norm_num) 1).mul (((pn.left 3).plus hs 7))).add
    (((pn.left 2).plus hs 35).lift (by norm_num))
  have pr := ((radar_growth m).mul ((radar_fee_growth pc).plus hs 2)).lift hl
  have pa := (((one m).right 14).lift (by norm_num : (1:ℝ) ≤ 1+1/2)).add
    ((push_growth m).plus ht 3)
  have pq := ((pr.add (hw.lift (by linarith))).add (pa.lift hl)).pre hu 7
  have pp := (pn.lift lh).add ((pq.pre hu 72).pre hu 1)
  exact (pe.lift hl).add (((checks_growth pc).lift lh).add (pp.pre hu 1))

theorem double_growth (m : α → ℕ) :
    Growth m (1/2) (fun a => 2*m a / frames (m a)) := by
  have pc := ((frame_growth m).plus (by norm_num) 2).left 2
  refine pc.mono (fun a => ?_)
  apply Nat.div_le_of_le_mul
  have ht : width (m a) < (frames (m a)+1)*(frames (m a)+1) := Nat.lt_succ_sqrt _
  rw [show (frames (m a)+1)*(frames (m a)+1) = frames (m a)*(frames (m a)+2)+1 by ring] at ht
  rw [mul_left_comm (frames (m a))]
  unfold width at ht
  omega

theorem grow_growth (hε : 0 < ε) (hw : Growth m (1+ε) w) (hu : Growth m (2+ε) u) :
    Growth m (5/2+ε)
      (fun a => Board.growW (m a) (frames (m a)) (w a) (u a) (2*m a)) := by
  have ht := ((one m).left 2).mul (turn_growth hε hw)
  have hr := ((dense_growth hε hu).add ((reset_growth m).lift (by linarith))).left 2
  have hp := (double_growth m).mul hr
  exact (ht.lift (by linarith : (1:ℝ)+(1+1/2+ε) ≤ 5/2+ε)).add (hp.lift (by linarith))

end Rank2.Internal.Star
