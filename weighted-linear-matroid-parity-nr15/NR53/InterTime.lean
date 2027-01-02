import NR53.UpdateTime

/-! The price factor for an arbitrary width, including the inverse and the narrow right hand product. -/
set_option autoImplicit false
noncomputable section
namespace NR53
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s δ : ℝ}
variable {m n b k j : ℕ}

def interUnits (m b : ℕ) := 1 + Real.sqrt b / (m:ℝ)^(1/4:ℝ)
def interTime (s : ℝ) (m b n : ℕ) := interUnits m b * wideTime s m n

theorem inter_one (m b : ℕ) : 1 ≤ interUnits m b :=
  le_add_of_nonneg_right (by positivity)

theorem wide_inter (s : ℝ) (m b n : ℕ) : wideTime s m n ≤ interTime s m b n :=
  le_mul_of_one_le_left (by unfold wideTime; positivity) (inter_one m b)

theorem inter_cover (hm : 0 < m) (hs : 2 ≤ s) :
    (m:ℝ)*n ≤ interTime s m b n := (wide_cover hm hs).trans (wide_inter ..)

theorem wide_le_inter (hb : 0 < b) (hbm : b ≤ m) (hs : 2 ≤ s) :
    wideTime (s+1/4) b n ≤ interTime s m b n := by
  have bm : (b:ℝ) ≤ m := by exact_mod_cast hbm
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have mp : (0:ℝ) < m := bp.trans_le bm
  have eq₀ : (b:ℝ)^(s+1/4-1) = Real.sqrt b * (b:ℝ)^(s-1-1/4) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add bp,show 1/2+(s-1-1/4)=s+1/4-1 by ring]
  have eq : Real.sqrt b/(m:ℝ)^(1/4:ℝ) * (m:ℝ)^(s-1) =
      Real.sqrt b * (m:ℝ)^(s-1-1/4) := by
    rw [div_mul_eq_mul_div,mul_div_assoc,← Real.rpow_sub mp]
  unfold wideTime interTime interUnits
  rw [wideTime,← mul_assoc,eq₀]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [add_mul,eq]
  apply le_add_of_nonneg_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le bm (by linarith)) (by positivity)

theorem inter_factor (p : 0 < k) (hm : 0 < m) (h : m^(k+j) ≤ b^(2*k)) :
    (m:ℝ)^((j:ℝ)/(4*k)) ≤ interUnits m b := by
  have pk : (0:ℝ) < k := by exact_mod_cast p
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have d : (m:ℝ)^(k+j) ≤ (b:ℝ)^(2*k) := by exact_mod_cast h
  have q := Real.rpow_le_rpow (by positivity) d (by positivity : (0:ℝ) ≤ 1/(4*(k:ℝ)))
  rw [← Real.rpow_natCast_mul mp.le,← Real.rpow_natCast_mul (Nat.cast_nonneg b)] at q
  push_cast at q
  rw [show ((k:ℝ)+j)*(1/(4*k))=j/(4*(k:ℝ))+1/4 by field_simp;ring,
    show 2*(k:ℝ)*(1/(4*k))=1/2 by field_simp;ring,Real.rpow_add mp,← Real.sqrt_eq_rpow] at q
  exact le_add_of_nonneg_of_le (by norm_num)
    ((le_div_iff₀ (by positivity : (0:ℝ)< (m:ℝ)^(1/4:ℝ))).mpr q)

/-! Amortization with an arbitrary positive real parameter. The parameter is only used in the proof. -/
def bend (m b : ℕ) := min (1 + (b:ℝ) / Real.sqrt m) (interUnits m b)

theorem bend_pos (m b : ℕ) : 0 ≤ bend m b := by
  unfold bend interUnits
  positivity

theorem inter_amortize {H : ℝ} (h : 0 < H) (m b : ℕ) :
    interUnits m b ≤ 1 + H + b/(Real.sqrt m * H) := by
  let x := Real.sqrt b / (m:ℝ)^(1/4:ℝ)
  have q : x^2 = b / Real.sqrt m := by
    unfold x
    rw [div_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast (by positivity),
      show ((1:ℝ)/4)*(2:ℕ) = 1/2 by norm_num,Real.sqrt_eq_rpow]
  rw [← div_div]
  change 1+x ≤ _
  have a : x ≤ H + x^2/H := by
    rw [← sub_le_iff_le_add',le_div_iff₀ h]
    have xp : 0 ≤ x := by unfold x; positivity
    nlinarith [sq_nonneg (x-H)]
  rw [q] at a
  linarith

theorem inter_bend (m b : ℕ) : interUnits m b ≤ 2*bend m b := by
  unfold bend
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply le_min
  · have g := inter_amortize (H:=1) (by norm_num) m b
    rw [mul_one] at g
    linarith [show (0:ℝ) ≤ b / Real.sqrt m by positivity]
  · linarith [inter_one m b]

end NR53
