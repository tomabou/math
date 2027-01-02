import OAI.LinearAlgebra.MatrixExponent.Rectangle.Rows
import Mathlib.Tactic.Linarith

/-!
The price U on the closed nonnegative octant. A dual representation
is useful both for rounding to a finite menu of formulas and for
linear interpolation of the bounds used in the online procedures.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Rect
open OAI.LinearAlgebra.MatrixExponent.Rectangle
variable {a b c x y z v : ℝ}

theorem arm_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x+y ≤ dStar x y z ∧ x+z ≤ dStar x y z ∧ y+z ≤ dStar x y z := by
  let t := x*y + y*z + z*x
  have h : 0 ≤ t := by unfold t; positivity
  have p : x*y*z/t ≤ z ∧ x*y*z/t ≤ y ∧ x*y*z/t ≤ x := by
    rcases h.eq_or_lt with e|e
    · simp [← e,hx,hy,hz]
    · simp only [div_le_iff₀ e]
      refine ⟨?_,?_,?_⟩
      · calc
          _ = z*(x*y) := by ring
          _ ≤ z*t := mul_le_mul_of_nonneg_left (by unfold t; exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))) hz
      · calc
          _ = y*(z*x) := by ring
          _ ≤ y*t := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hy
      · calc
          _ = x*(y*z) := by ring
          _ ≤ x*t := mul_le_mul_of_nonneg_left
            ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))) hx
  unfold t at p
  unfold dStar
  exact ⟨by linarith [p.1],by linarith [p.2.1],by linarith [p.2.2]⟩

theorem load_sum (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    load a b c x y z ≤ (a+b+c)*dStar x y z := by
  obtain ⟨u,v,w⟩ := arm_le hx hy hz
  unfold load
  linarith only [mul_le_mul_of_nonneg_left u ha,mul_le_mul_of_nonneg_left v hb,
    mul_le_mul_of_nonneg_left w hc]

theorem at_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a = 0 ∨ b = 0 ∨ c = 0) : U a b c = a+b+c := by
  unfold U
  split_ifs with h₁ h₂
  · have : c = 0 := by rw [le_min_iff] at h₁; grind
    simp [this,benchmark]
  · rw [min_eq_left h₂] at h₁
    have : a = 0 := by grind
    simp [this,benchmark]
  · rw [min_eq_right (le_of_not_ge h₂)] at h₁
    have : b = 0 := by grind
    simp [this,benchmark,add_comm]

theorem price_load (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    load a b c x y z ≤ U a b c*dStar x y z := by
  by_cases h : a = 0 ∨ b = 0 ∨ c = 0
  · rw [at_zero ha hb hc h]
    exact load_sum ha hb hc hx hy hz
  · push Not at h
    exact (polar (ha.lt_of_ne' h.1) (hb.lt_of_ne' h.2.1) (hc.lt_of_ne' h.2.2)).bound
      x y z hx hy hz

theorem price_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → load a b c x y z ≤ v*dStar x y z) :
    U a b c ≤ v := by
  have ab : a + b ≤ v := by simpa [load,dStar] using h 1 0 0 zero_le_one le_rfl le_rfl
  have ac : a + c ≤ v := by simpa [load,dStar] using h 0 1 0 le_rfl zero_le_one le_rfl
  have bc : b + c ≤ v := by simpa [load,dStar] using h 0 0 1 le_rfl le_rfl zero_le_one
  by_cases p : a = 0 ∨ b = 0 ∨ c = 0
  · rw [at_zero ha hb hc p]
    grind
  push Not at p
  have hw := polar (ha.lt_of_ne' p.1) (hb.lt_of_ne' p.2.1) (hc.lt_of_ne' p.2.2)
  have uv : area a b c ≤ v := max_le ab (max_le ac bc)
  by_contra! vo
  obtain ⟨x,y,z,hx,hy,hz,e⟩ := hw.achieves (uv.trans_lt vo)
  exact (not_lt_of_ge (e.symm.trans_le (h x y z hx.le hy.le hz.le)))
    (mul_lt_mul_of_pos_right vo (dStar_pos hx hy hz))

theorem price_simple (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    U a b c ≤ a+b+c := price_le ha hb hc fun _ _ _ => load_sum ha hb hc

theorem rounding {i j k d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (ia : i ≤ d*a+1) (jb : j ≤ d*b+1) (kc : k ≤ d*c+1) :
    U i j k ≤ d*U a b c+3 := by
  apply price_le hi hj hk
  intro x y z hx hy hz
  have ab := add_le_add ia jb
  have ac := add_le_add ia kc
  have bc := add_le_add jb kc
  have h := mul_le_mul_of_nonneg_left (price_load ha hb hc hx hy hz) hd
  have e := load_sum (a:=1) (b:=1) (c:=1) zero_le_one zero_le_one zero_le_one hx hy hz
  unfold load at *
  linarith only [h,e,mul_le_mul_of_nonneg_left ab hx,mul_le_mul_of_nonneg_left ac hy,
    mul_le_mul_of_nonneg_left bc hz]

end NR15.Rect
