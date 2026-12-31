import Rank2.Internal.SpinProof

/-! Operation bounds for the paid sampling and reclassification
routines. The only superquadratic tasks here are principal solves
and simultaneous avoidance on quadratically many short rows. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Cut
variable {I : Type} {m w j : I → ℕ} {s ε : ℝ}

theorem amount_eq (m : ℕ) : amount m = m*(m*Fintype.card Goal)+samples := by
  rw [amount,Online.Numbered.size_card]
  simp only [Task,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

def factor := 1 + Fintype.card Goal + samples

theorem amount_bound (m : ℕ) : width (amount m) ≤ factor * width m ^ 2 := by
  rw [width,amount_eq,factor,width,add_mul,add_mul,one_mul]
  have hh : m*m ≤ (1+m)^2 := by nlinarith
  have ha : 1 ≤ (1+m)^2 := by nlinarith
  have hb : m*(m*Fintype.card Goal) ≤ Fintype.card Goal*(1+m)^2 := by
    rw [← mul_assoc,mul_comm]
    exact Nat.mul_le_mul_left _ hh
  have hc := Nat.le_mul_of_pos_right samples ha
  omega

theorem amount_growth (m : I → ℕ) : Growth m 2 (fun i => amount (m i)) := by
  have hm := Growth.one m
  have ht := (hm.mul (hm.right (Fintype.card Goal))).lift (by norm_num : (1:ℝ)+1 ≤ 2)
  exact (ht.plus (by norm_num) samples).mono (fun i => (amount_eq _).le)

theorem avoid_growth (hε : 0 < ε) (hj : Growth (fun i => amount (m i)) (1+ε/2) j) :
    Growth m (5/2+ε) j := by
  obtain ⟨B,hB,hb⟩ := (amount_growth m).pre (by norm_num) 1
  obtain ⟨D,hD,hd⟩ := hj
  have hs : 0 < 1+ε/2 := by linarith
  refine Growth.lift (s := 2*(1+ε/2)) ⟨D*B^(1+ε/2),by positivity,?_⟩ (by linarith)
  intro i
  have he := Real.rpow_le_rpow (by positivity) (hb i) hs.le
  rw [Real.mul_rpow hB.le (by positivity),← Real.rpow_mul (by positivity)] at he
  rw [mul_assoc]
  exact (hd i).trans (mul_le_mul_of_nonneg_left he hD.le)

theorem sample_growth (hs : 2 ≤ s) (hj : Growth m s j) :
    Growth m s (fun i => sampleW (m i) (j i)) := by
  have hz : 0 ≤ s := by linarith
  have hd := (((amount_growth m).lift hs).right (fee+2)).add hj
  exact ((hd.plus hz (samples*4)).left samples).pre hz (samples*3)

theorem change_growth (m : I → ℕ) (B : Bool) : Growth m 2 (fun i => changeW (m i) B) :=
  (((Growth.one m).right (2*(2+cap (deltas B)+32+1)+1+2)).lift (by norm_num)).add
    (Bridge.area_growth m (unitW B))

theorem test_growth (hs : 2 ≤ s) (hw : Growth m s w) (B : Bool) :
    Growth m s (fun i => testW (m i) (w i) B) :=
  ((change_growth m B).lift hs).add
    (translate_growth (by linarith) (((refresh_growth m).lift hs).add hw))

theorem partial_growth (hs : 2 ≤ s) (hw : Growth m s w) (B : Bool) :
    Growth m s (fun i => partialW (m i) (w i) B) := by
  have hp := (Docket.produce_growth m 2).add (((Growth.one m).right 3).pre (by norm_num) 1)
  have he := ((Star.pairs m).right (Read.detectW 2 42 + 1)).add (hp.lift (by norm_num))
  exact test_growth hs ((he.lift hs).add ((invoke_growth hs hw).pre (by linarith) 1)) B

theorem classify_growth (m : I → ℕ) : Growth m 2 (fun i => classifyW (m i)) := by
  have hg (k : ℕ) : Growth m 2 (fun i => m i * k) :=
    ((Growth.one m).right k).lift (by norm_num)
  have hm := Growth.one m
  have hb := (hm.mul ((((hm.right 23).plus (by norm_num) 3)).plus (by norm_num) 2)).lift
    (by norm_num : (1:ℝ)+1 ≤ 2)
  have hc := (hm.mul ((((hm.right 28).plus (by norm_num) 3)).plus (by norm_num) 2)).lift
    (by norm_num : (1:ℝ)+1 ≤ 2)
  have hr := (((Star.pairs m).right 24).plus (by norm_num) 12).add (Bag.extract_cost m)
  have hh := (hm.mul (((hm.right 20).add ((hm.right 20).plus (by norm_num) 1)).plus
    (by norm_num) 2)).lift (by norm_num : (1:ℝ)+1 ≤ 2)
  exact (hb.add (hr.add (hc.add (hh.add (hg 5))))).add ((roster_growth m).lift (by norm_num))

theorem branch_growth (m : I → ℕ) : Growth m 2 (fun i => branchW (m i)) := by
  have hg := Docket.graph_growth m
  exact (hg.add (((change_growth m true).add (refresh_growth m)).add hg)).add
    (classify_growth m)

theorem every_growth (hs : 2 ≤ s) (hw : Growth m s w) :
    Growth m s (fun i => everyW (m i) (w i)) := by
  have hz : 0 ≤ s := by linarith
  exact ((hw.plus hz 1).left samples).add
    ((((Growth.one m).lift (by linarith)).right 3).pre hz 1)

theorem principal_growth (hs : 2 ≤ s) (hw : Growth m s w) :
    Growth m s (fun i => principalW (m i) (w i)) := by
  have hz : 0 ≤ s := by linarith
  have hp := (partial_growth hs hw false).add ((partial_growth hs hw true).pre hz 1)
  have ht := every_growth hs (test_growth hs (single_growth hs hw) true)
  exact (every_growth hs hp).add ((((branch_growth m).lift hs).add ht).pre hz 1)

theorem solve_growth (hε : 0 < ε) (hw : Growth m (5/2+ε) w)
    (hj : Growth (fun i => amount (m i)) (1+ε/2) j) :
    Growth m (5/2+ε) (fun i => solveW (m i) (w i) (j i)) := by
  have hs : (2:ℝ) ≤ 5/2+ε := by linarith
  exact ((sample_growth hs (avoid_growth hε hj)).add (principal_growth hs hw)).pre
    (by linarith) aimW

end Rank2.Internal.Sack.Spin
