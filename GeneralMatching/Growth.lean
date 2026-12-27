import GeneralMatching.ScheduleBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! §6　実数指数の上界。空入力は別に扱う。 -/
namespace GM
open Schedule
noncomputable section

def rate (z : ℝ) (G : Graph) : ℝ := 1 + G.m * (G.n:ℝ)^z
def perTrial (ε : ℝ) (G : Graph) : ℝ := 1 + (G.m:ℝ)^(1+ε/2)

variable {G H : Graph} {z ε C : ℝ} {B : ℕ}

theorem rate_one (z : ℝ) (G : Graph) : 1 ≤ rate z G :=
  le_add_of_nonneg_right (by positivity)

theorem rate_pos (z : ℝ) (G : Graph) : 0 < rate z G := lt_of_lt_of_le zero_lt_one (rate_one z G)

theorem rate_edges (hz : 0 ≤ z) (G : Graph) : (G.m:ℝ) ≤ rate z G := by
  by_cases hn : G.n = 0
  · have he : G.edges = [] := by
      by_contra he
      obtain ⟨e,ha⟩ := List.exists_mem_of_ne_nil _ he
      have := (G.bounds e ha).1
      omega
    simp [rate,Graph.m,he]
  · have hu := Real.one_le_rpow (show (1:ℝ) ≤ G.n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hz
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hu).trans (le_add_of_nonneg_left zero_le_one)

theorem rate_expand (hz : 0 ≤ z) (hn : H.n ≤ 2*G.n) (hm : H.m ≤ 4*G.m) :
    rate z H ≤ (4*(2:ℝ)^z) * rate z G := by
  have hp := Real.one_le_rpow (show (1:ℝ) ≤ 2 by norm_num) hz
  have ha := Real.rpow_le_rpow (Nat.cast_nonneg H.n) (show (H.n:ℝ) ≤ 2*G.n by exact_mod_cast hn) hz
  have hb := mul_le_mul (show (H.m:ℝ) ≤ 4*G.m by exact_mod_cast hm) ha
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hb
  unfold rate
  linarith only [hb,hp]

theorem perTrial_le (h : Normal G) (hε : 0 < ε) : perTrial ε G ≤ rate ε G := by
  have hm : (G.m:ℝ) ≤ (G.n:ℝ)^2 := by exact_mod_cast h.size.2
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hm (half_pos hε).le
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hpow
  rw [perTrial,rate,Real.rpow_add_of_nonneg (Nat.cast_nonneg _) zero_le_one (half_pos hε).le,
    Real.rpow_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))

theorem rate_times (h : Normal G) (hε : 0 < ε) (hz : 0 ≤ z) :
    ((G.n:ℝ)^z+1)*rate ε G ≤ 4 * rate (z+ε) G := by
  have hp := rate_one (z+ε) G
  by_cases hn : G.n = 0
  · have hm : G.m = 0 := by have := h.size.2; simp [hn] at this; exact this
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg G.n) (show (G.n:ℝ) ≤ 1 by simp [hn]) hz
    simp only [Real.one_rpow] at hle
    simp only [rate,hm,Nat.cast_zero,zero_mul,add_zero,mul_one]
    linarith
  have hn1 : 1 ≤ (G.n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hm1 : 1 ≤ (G.m:ℝ) := by
    have := h.size.1
    exact_mod_cast (show 1 ≤ G.m by omega)
  have ha := Real.one_le_rpow hn1 hz
  have hb := Real.one_le_rpow hn1 hε.le
  have hc := mul_le_mul hm1 hb zero_le_one (Nat.cast_nonneg _)
  have hd := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (show 1 ≤ G.m * (G.n:ℝ)^ε by simpa using hc))
  unfold rate
  rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg _) hz hε.le]
  nlinarith only [ha,hc,hd]

def factor (C : ℝ) := 1200000*(C+1)
theorem combine (h : Normal G) (hε : 0 < ε) (hz : 0 ≤ z) (hc : 0 ≤ C)
    (hb : (B:ℝ) ≤ C * perTrial ε G) {a : ℕ} (ha : (a:ℝ) ≤ (G.n:ℝ)^z) :
    230000*((a:ℝ)+1)*(B+1) + 85000*G.n ≤ factor C * rate (z+ε) G := by
  have hr := rate_one ε G
  have h₁ : (B:ℝ)+1 ≤ (C+1)*rate ε G := by
    rw [add_mul,one_mul]
    exact add_le_add (hb.trans (mul_le_mul_of_nonneg_left (perTrial_le h hε) hc)) hr
  have h₂ := mul_le_mul (add_le_add_left ha 1) h₁ (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (rate_times h hε hz) (show 0 ≤ C+1 by linarith)
  have h₄ : (G.n:ℝ) ≤ 2*rate (z+ε) G :=
    le_trans (by exact_mod_cast h.size.1 : (G.n:ℝ) ≤ 2*G.m)
      (mul_le_mul_of_nonneg_left (rate_edges (by linarith) G) (by norm_num))
  have h₅ := mul_nonneg hc (rate_pos (z+ε) G).le
  unfold factor
  linarith only [h₂,h₃,h₄,h₅,(rate_pos (z+ε) G)]

theorem mean_growth (h : Normal G) (hε : 0 < ε) (hc : 0 ≤ C)
    (hb : (B:ℝ) ≤ C * perTrial ε G) :
    (averageCap G.n B:ℝ) ≤ factor C * rate (1/2+ε) G := by
  have hs : (G.n.sqrt:ℝ) ≤ (G.n:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le _
  apply le_trans _ (combine h hε (by norm_num) hc hb hs)
  unfold averageCap
  push_cast
  gcongr
  norm_num

theorem path_growth (h : Normal G) (hε : 0 < ε) (hc : 0 ≤ C)
    (hb : (B:ℝ) ≤ C * perTrial ε G) :
    (pathCap G.n B:ℝ) ≤ factor C * rate (1+ε) G := by
  apply le_trans _ (combine h hε zero_le_one hc hb (a:=G.n) (Real.rpow_one _).ge)
  unfold pathCap
  push_cast
  exact le_add_of_nonneg_right (by positivity)

end
end GM
