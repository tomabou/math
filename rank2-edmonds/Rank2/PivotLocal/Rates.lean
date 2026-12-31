import Rank2.PivotLocal.Scale

/-! Time of one phase, including panel updates and the execution of the local improvement code. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}
  {S : Support m} {N : ℕ}
  {δ ε : ℝ} {C Q r i j l B : ℕ} {D₀ : ℝ}

namespace Rates

def base (r l : ℕ) (δ : ℝ) := (r:ℝ)^l * (r:ℝ)^(450*δ)

theorem pad (hr : 1 ≤ (r:ℝ)) (hδ : 0 < δ) (l : ℕ) :
    (r:ℝ)^l ≤ base r l δ :=
  le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr (by positivity))

theorem thin_cost (hr : 1 ≤ (r:ℝ)) (hδ : 0 < δ)
    (hj : j ≤ 225) (hl : j*4 ≤ l) (C : ℕ) :
    (thinCost C (r^j) δ:ℝ) ≤ ((C:ℝ)+14)*base r l δ := by
  let s := r^j*r^j
  have hd : (s:ℝ)^(2+δ) ≤ base r l δ := by
    unfold s base
    rw [← pow_add,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_natCast,← Real.rpow_add (by positivity)]
    have hi : (↑(j+j):ℝ) ≤ 450 := by exact_mod_cast (by omega : j+j ≤ 450)
    have hg : (↑(j+j):ℝ) * 2 ≤ l := by exact_mod_cast (by omega : (j+j) * 2 ≤ l)
    exact Real.rpow_le_rpow_of_exponent_le hr (by nlinarith)
  have hn : ((s*s:ℕ):ℝ) ≤ base r l δ := by
    unfold s
    rw [← pow_add,← pow_add,Nat.cast_pow]
    exact (pow_le_pow_right₀ hr (by omega : j+j+(j+j) ≤ l)).trans (pad hr hδ l)
  have h₁ := one_le_pow₀ hr (n := l) |>.trans (pad hr hδ l)
  have hc := (Nat.ceil_lt_add_one (show 0 ≤ (C:ℝ)*(s:ℝ)^(2+δ) by positivity)).le
  have hp := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) C)
  rw [thinCost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  unfold s at *
  linarith

theorem core_cost (hr : 1 ≤ (r:ℝ)) (hδ : 0 < δ) (hD : 0 < D₀)
    (hm : width m ≤ r^400) (hl : 800 ≤ l) (hi : 400+i*9 ≤ l)
    (ht : (t:ℝ) ≤ D₀*(width m:ℝ)^δ*((width m:ℝ)^2+width m*((r^i:ℕ):ℝ)^9)) :
    (t:ℝ) ≤ (2*D₀)*base r l δ := by
  have hu : (width m:ℝ) ≤ (r:ℝ)^400 := by exact_mod_cast hm
  have hp : (width m:ℝ)^δ ≤ (r:ℝ)^(450*δ) := by
    rw [show (450:ℝ) = ↑(450:ℕ) by norm_num,Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (hu.trans (pow_le_pow_right₀ hr
      (by decide : 400 ≤ 450))) hδ.le
  have ha : (width m:ℝ)^2 ≤ (r:ℝ)^l := by
    refine (pow_le_pow_left₀ (by positivity) hu _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hr hl
  have hb : (width m:ℝ)*((r^i:ℕ):ℝ)^9 ≤ (r:ℝ)^l := by
    rw [Nat.cast_pow,← pow_mul]
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (r:ℝ)^(i*9))).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hr hi
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hp hD.le) (add_le_add ha hb)
    (by positivity) (by positivity)
  exact (ht.trans h).trans (by unfold base; ring_nf; exact le_rfl)

def factor (B C : ℕ) (D : ℝ) := ((B:ℝ)+1)*(2*D+1+228*((C:ℝ)+14))

theorem phase (hr : 1 ≤ (r:ℝ)) (hδ : 0 < δ) (hD : 0 < D₀) (ha : a+l ≤ 1198)
    (ht : (t:ℝ) ≤ (2*D₀)*base r l δ)
    (hw : (w:ℝ) ≤ ((C:ℝ)+14)*base r l δ) (B : ℕ) :
    (((B*r^a+1)*Team.calls t w:ℕ):ℝ) ≤ factor B C D₀*base r 1198 δ := by
  rw [Nat.cast_mul]
  have hn : (↑(B*r^a+1):ℝ) ≤ ((B:ℝ)+1)*(r:ℝ)^a := by
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow]
    linarith [one_le_pow₀ hr (n := a)]
  have hu := one_le_pow₀ hr (n := l) |>.trans (pad hr hδ l)
  have hb : (Team.calls t w:ℝ) ≤ (2*D₀+1+228*((C:ℝ)+14))*base r l δ := by
    simp only [Team.calls,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    linarith
  refine (mul_le_mul hn hb (by positivity) (by positivity)).trans ?_
  unfold factor base
  rw [mul_mul_mul_comm,← mul_assoc ((r:ℝ)^a),← pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr ha) (by positivity)

end Rates
end Rank2.PivotLocal
