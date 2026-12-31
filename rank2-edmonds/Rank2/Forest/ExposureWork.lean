import Rank2.Forest.ExposureSize

/-! Composition of the uniform work estimates. A complete
comparison strategy has O(m²) queries and O(m) motions.
Only the block refreshes call the rectangular multiplier. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play Polynomial
open Internal.Bridge (size frames)
open scoped Classical
variable {α : Type} {L m k w r N H h j : α → ℕ} {ε : ℝ}

def tally (m k w r : ℕ) :=
  prepareW m k +
   ((m*m*askFee k + (capacity m*unitFee k + (m*m*testFee k +
      (12*m*stepW m k w + 12*m/k*Book.rebuildW m k r)))) + reserve m k)

theorem tally_ok {m k d : ℕ} (f : Gear d m k) : totalW f = tally m k f.w f.r := by
  unfold totalW startW bill Gear.elapsed tally
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.zero_div,zero_add,Nat.sub_zero]

theorem capacity_growth (m : α → ℕ) : Growth m 2 (fun a => capacity (m a)) := by
  have pm := (Growth.one m).plus (by norm_num) 1
  have h := ((pm.mul pm).left 30).lift (by norm_num : (1:ℝ)+1 ≤ 2)
  exact h.mono (fun a => by rw [←sq]; exact capacity_le _)

theorem sub_growth (m : α → ℕ) : Growth m (1/2) (fun a => subW (frames (m a))) :=
  ((((Bridge.read_growth m).plus (by norm_num) 2).left 13).plus (by norm_num) 2).left 13

theorem ask_growth (m : α → ℕ) : Growth m (1/2) (fun a => askFee (frames (m a))) :=
  ((sub_growth m).plus (by norm_num) probeCap).plus (by norm_num) 1

theorem sample_growth (m : α → ℕ) : Growth m (1/2) (fun a => sampleW (frames (m a))) :=
  ((sub_growth m).plus (by norm_num) (cap readFace)).pre (by norm_num) 24

theorem test_growth (m : α → ℕ) : Growth m (1/2) (fun a => testFee (frames (m a))) :=
  ((sample_growth m).plus (by norm_num) (cap (Read.test 6))).plus (by norm_num) 1

theorem exit_growth (m : α → ℕ) : Growth m (1+1/2) (fun a => reserve (m a) (frames (m a))) := by
  have h₁ : (0:ℝ) ≤ 1/2 := by norm_num
  have h₂ : (0:ℝ) ≤ 1+1/2 := by norm_num
  have p := (((sample_growth m).plus h₁ (cap (Frag.choose 6))).plus h₁ 32).plus h₁ 1
  have q := ((p.left 6).plus h₁ 1).plus h₁ 2
  have r := (((Growth.one m).right 7).plus (by norm_num) 9).lift (by norm_num : (1:ℝ) ≤ 1+1/2)
  exact (((Growth.one m).mul q).add r).plus h₂ 9

theorem prepare_growth (m : α → ℕ) :
    Growth m 2 (fun a => prepareW (m a) (frames (m a))) :=
  (((Growth.one m).right 3).lift (by norm_num)).add
    ((Bridge.area_growth m 4).add (Bridge.reset_growth m))

theorem record_growth (m : α → ℕ) :
    Growth m (1+1/2) (fun a => recordW (m a) (frames (m a))) := by
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  have he : (0:ℝ) ≤ 1+1/2 := by norm_num
  have pr := (Bridge.read_growth m).plus hs 2
  have pi := (pr.left 2).plus hs 2
  have pv := ((pi.left 2).add (pi.left 1)).plus hs (cap Book.oneRow)
  have pl := (Bridge.row_growth m).mul (pv.plus hs 2)
  have pn := (((Bridge.row_growth m).mul pr).plus he 2).left 2
  exact ((pl.add pn).plus he 2).pre he 5

theorem step_growth (hε : 0 < ε) (hw : Growth m (1+ε) w) :
    Growth m (1+1/2+ε) (fun a => stepW (m a) (frames (m a)) (w a)) := by
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  have h : (1:ℝ)+1/2 ≤ 1+1/2+ε := by linarith
  have hp := (((sub_growth m).pre hs 24).plus hs sliceCap).plus hs 2
  exact ((((count_growth m).mul hp).lift h).add (hw.lift (by linarith))).add
    ((record_growth m).lift h)

theorem tally_growth (hε : 0 < ε) (hw : Growth m (1+ε) w) (hr : Growth m (2+ε) r) :
    Growth m (5/2+ε) (fun a => tally (m a) (frames (m a)) (w a) (r a)) := by
  have hm := Growth.one m
  have hh := (hm.mul hm).lift (by norm_num : (1:ℝ)+1 ≤ 2)
  have h₁ : (2:ℝ)+1/2 ≤ 5/2+ε := by linarith
  have hu := (ask_growth m).add ((test_growth m).left 40)
  have ha := ((capacity_growth m).mul hu).lift h₁
  have hb := (hh.mul (ask_growth m)).lift h₁
  have hc := (hh.mul (test_growth m)).lift h₁
  have hs := ((hm.left 12).mul (step_growth hε hw)).lift
    (by linarith : (1:ℝ)+(1+1/2+ε) ≤ 5/2+ε)
  have hd := (Bridge.dense_growth hε hr).add ((Bridge.reset_growth m).lift (by linarith))
  have ht := ((time_growth m).mul hd).lift (by linarith : (1:ℝ)/2+(2+ε) ≤ 5/2+ε)
  exact ((prepare_growth m).lift (by linarith)).add
    ((hb.add (ha.add (hc.add (hs.add ht)))).add ((exit_growth m).lift (by linarith)))

end Rank2.Expose.Device

