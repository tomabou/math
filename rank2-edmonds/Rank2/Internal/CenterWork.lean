import Rank2.Internal.PanelWork

/-! Combined work estimate. The decision variant never runs the
growth loop or the final raw-coordinate recovery. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Growth Board
open Bridge (frames frame_growth point_growth)

def exponent (need : Bool) (ε : ℝ) := if need then 5/2+ε else 9/4+ε

variable {α : Type} {m w : α → ℕ} {F : α → Fee} {need : Bool} {ε : ℝ}

theorem exponent_lb (need : Bool) (ε : ℝ) : 9/4+ε ≤ exponent need ε := by
  rw [exponent]; split <;> linarith

theorem short_growth (m : α → ℕ) (k : ℕ) :
    Growth m 1 (fun a => Short.cost (m a) k) := by
  have hl : (0:ℝ) ≤ 1 := by norm_num
  let w := 24+Read.dataW k 42+cap (Frag.choose k)
  have ps := ((one m).right (k*(w+32+1)+1+2)).pre hl 1
  exact ((ps.add ((one m).right 7)).pre hl 1).pre hl 5

structure Costs (m : α → ℕ) (F : α → Fee) (ε : ℝ) : Prop where
  bool : Growth m (9/4+ε) (fun a => (F a).bool)
  avoid : Growth m (1+ε) (fun a => (F a).avoid)
  thin : Growth m (2+ε) (fun a => (F a).thin)
  square : Growth m (9/4+ε) (fun a => (F a).square)
  invert : Growth m (9/4+ε) (fun a => (F a).invert)

namespace Costs
variable (hc : Costs m F ε) (hε : 0 < ε)
include hc hε

theorem recover (k : ℕ) :
    Growth m (9/4+ε) (fun a => Short.recoverW (m a) k (F a)) := by
  have ht : (1:ℝ) ≤ 9/4+ε := by linarith
  exact ((((one m).right 8).lift ht).add (point_growth hε hc.square hc.invert)).add
    ((short_growth m k).lift ht)

theorem develop :
    Growth m (5/2+ε) (fun a => developW (m a) (frames (m a)) (F a)) := by
  have ht : (2:ℝ) ≤ 5/2+ε := by linarith
  have hp := Panel.finish_growth ht (hc.bool.lift (by linarith))
  have hh := ((fill_growth m).lift (by linarith : (5:ℝ)/2 ≤ 5/2+ε)).add hp
  exact ((begin_growth m).lift ht).add ((grow_growth hε hc.avoid hc.thin).add hh)

theorem win :
    Growth m (5/2+ε) (fun a => winW (m a) (frames (m a)) (F a)) := by
  have hp := (((one m).right 3).plus (by norm_num) 72).lift (by linarith : (1:ℝ) ≤ 5/2+ε)
  have hr := (hp.add (hc.develop hε)).pre (by linarith) 1
  exact hr.add ((hc.recover hε 5).lift (by linarith))

theorem supplement (need : Bool) :
    Growth m (exponent need ε) (fun a => extra need (m a) (frames (m a)) (F a)) := by
  cases need
  · exact (const m 0).lift (show (0:ℝ) ≤ 9/4+ε by linarith)
  · exact hc.win hε

theorem center (need : Bool) :
    Growth m (exponent need ε) (fun a => Cut.centerW need (m a) (frames (m a)) (F a)) := by
  have ht := exponent_lb need ε
  have hp : (2:ℝ) ≤ exponent need ε := by linarith
  have hu : (0:ℝ) ≤ exponent need ε := by linarith
  have pa := ((((one m).right 3).lift (by linarith : 1 ≤ exponent need ε)).add
    (hc.supplement hε need)).pre hu 2
  have hs := (Panel.initial_growth hp (hc.bool.lift ht)).add pa
  exact (((assemble_growth m).lift hp).add hs).pre hu 1

theorem full (hw : Growth m (exponent need ε) w) :
    Growth m (exponent need ε)
      (fun a => Cut.fullW need (m a) (frames (m a)) (w a) (F a)) := by
  have ht := exponent_lb need ε
  have hp := ((one m).mul ((((one m).right 13).plus (by norm_num) 1).plus (by norm_num) 1)).lift
    (by linarith : (1:ℝ)+1 ≤ exponent need ε)
  exact ((area m Cut.cellsW).lift (by linarith)).add (hp.add (hw.add (hc.center hε need)))

end Costs
end Rank2.Internal.Star
