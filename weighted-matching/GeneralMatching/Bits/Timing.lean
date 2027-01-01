import GeneralMatching.Program

/-!
# 入力辺数だけによる全経路の多項式上界

ε と 1/10 の小さい方に合わせてパラメータを選ぶ。同じプログラムに対し、
ε で本来の二つの時間上界を、1/10 でビット長の評価に使う指数 21/10 の上界を得る。
孤立点が多い入力も扱うため、頂点数を辺数で抑えるのは正規化後に限る。
-/
namespace GM.Bits
open Fresh
noncomputable section

variable {p : WM.Near.Plan} {H : ℕ} {δ ε C : ℝ}

/-- パラメータを変えずに一試行の時間上界の指数を緩める。 -/
private theorem relax (t : Cleanup.Tuned cleanup p H δ C) (hd : 0 < δ) (le : δ ≤ ε) :
    Cleanup.Tuned cleanup p H ε C := by
  refine ⟨t.nonneg,t.levels,fun J h => (t.cost J h).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ t.nonneg
  unfold perTrial
  apply add_le_add_left
  by_cases hm : J.m = 0
  · rw [hm,Nat.cast_zero,Real.zero_rpow (by linarith : 1+δ/2 ≠ 0),
      Real.zero_rpow (by linarith : 1+ε/2 ≠ 0)]
  · apply Real.rpow_le_rpow_of_exponent_le _ (by linarith)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm

private theorem side (G : Graph) (q : Objective) :
    rate (1+1/10) (normalized G q) ≤ (8*((G.m:ℝ)+1))^(21/10:ℝ) := by
  let r := 8*((G.m:ℝ)+1)
  have hr : 1 ≤ r := by unfold r; linarith [Nat.cast_nonneg (α:=ℝ) G.m]
  have hm := (small G q).2
  have hn := (Fresh.norm G q).size.1
  have m : ((normalized G q).m:ℝ)+1 ≤ r := by
    unfold r; exact_mod_cast (by omega : (normalized G q).m+1 ≤ 8*(G.m+1))
  have n : ((normalized G q).n:ℝ) ≤ r := by
    unfold r; exact_mod_cast (by omega : (normalized G q).n ≤ 8*(G.m+1))
  have hz : (0:ℝ) ≤ 1 + 1/10 := by norm_num
  unfold rate
  calc
    _ ≤ r^(1+1/10:ℝ) * ((normalized G q).m+1) := by
      rw [mul_add,mul_one,mul_comm (r^_),add_comm _ (r^_)]
      exact add_le_add (Real.one_le_rpow hr hz)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) n hz)
          (by positivity))
    _ ≤ r^(1+1/10:ℝ) * r := mul_le_mul_of_nonneg_left m (by unfold r; positivity)
    _ = _ := by
      rw [← Real.rpow_add_one (by linarith : r ≠ 0),
        show (1+1/10+1:ℝ) = 21/10 by norm_num]

private theorem bound (t : Cleanup.Tuned cleanup p H (1/10) C)
    (G : Graph) (s : Scratch) (a b : Stream) :
    (((program p H).run G.input (state s a b)).time : ℝ) ≤
      (2*factor (2*C)+12500) * (8*((G.m:ℝ)+1))^(21/10:ℝ) := by
  have l := Fresh.certify t (by norm_num) (Fresh.norm G (cardBonus G.edges))
  have r := Fresh.certify t (by norm_num) (Fresh.norm G ordinary)
  have h := (Nat.cast_le (α:=ℝ)).mpr (execute l r s a b).2
  push_cast at h
  apply h.trans
  have hf : 0 ≤ factor (2*C) := by unfold factor; have := t.nonneg; positivity
  have hl := (l.path a).trans (mul_le_mul_of_nonneg_left (side G (cardBonus G.edges)) hf)
  have hr := (r.path b).trans (mul_le_mul_of_nonneg_left (side G ordinary) hf)
  have h₀ := Nat.cast_nonneg (α:=ℝ) G.m
  have hp := Real.self_le_rpow_of_one_le (by linarith : 1 ≤ 8*((G.m:ℝ)+1))
    (by norm_num : (1:ℝ) ≤ 21/10)
  unfold perfectSide freeSide
  linarith only [hl,hr,h₀,hp]

/-- 十乗して指数の分母を払い、入力辺数の整数多項式で抑える。 -/
theorem tenth (t : Cleanup.Tuned cleanup p H (1/10) C) :
    ∃ D : ℕ, ∀ (G : Graph) (s : Scratch) (a b : Stream),
      ((program p H).run G.input (state s a b)).time^10 ≤ D*(G.m+1)^21 := by
  let B := 2*factor (2*C)+12500
  obtain ⟨D,cap⟩ := exists_nat_ge (B^10*8^21)
  refine ⟨D+1,fun G s a b => ?_⟩
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (bound t G s a b) 10
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (21/10:ℝ)*(↑(10:ℕ)) = ↑(21:ℕ) by norm_num,
    Real.rpow_natCast,mul_pow,← mul_assoc] at h
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_right
    (cap.trans (le_add_of_nonneg_right zero_le_one)) (by positivity))

/-- 元の期待・最悪時間と、ビット長評価用の一様な多項式時間を同時に満たす。 -/
theorem tune (ε : ℝ) (he : 0 < ε) :
    ∃ (p : WM.Near.Plan) (H : ℕ) (C : ℝ) (D : ℕ),
      0 < C ∧ Guarantee ε C (program p H) ∧
      (∃ A, Cleanup.Tuned cleanup p H ε A) ∧
      ∀ (G : Graph) (s : Scratch) (a b : Stream),
        ((program p H).run G.input (state s a b)).time^10 ≤ D*(G.m+1)^21 := by
  have hd : 0 < min ε (1/10) := lt_min he (by norm_num)
  obtain ⟨p,H,C,t⟩ := cleanup.parameters hd
  obtain ⟨D,time⟩ := tenth (relax t hd (min_le_right ..))
  have hc := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) t.nonneg
  have cert := relax t hd (min_le_left ..)
  refine ⟨p,H,_,D,?_,Fresh.combine he hc (fun _ h => Fresh.certify cert he h),
    ⟨_,cert⟩,time⟩
  unfold coefficient factor
  positivity

end
end GM.Bits
