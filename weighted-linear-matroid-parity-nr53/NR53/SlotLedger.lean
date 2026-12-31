import NR53.InterRun
import NR53.GainBatches

/-! Charge the width term and the unsuccessful short batches to different parts of one ledger. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Ordinary.Route
open Finset
variable {F : Type} [Field F] {r m N k L : ℕ} {x : Input F} {u : Answer}
  {δ : ℝ} {I : Type*} {f : Service F}
variable [DecidableEq F] {v R : ℕ}
open NR53.Interval
variable {g t q A M : ℕ} {H : ℝ}

theorem bent_factor (p : 0 < r) (c : 0 < A) (h : 1 ≤ H)
    (b : q ≤ g+3*A*logFactor r) (w : t ≤ 12*r*logFactor r) :
    2+2*(A:ℝ)+q+q*(1+H)+t/(Real.sqrt r*H) ≤
      (13*A*H+3*g*H+12*Real.sqrt r/H)*logFactor r := by
  have rp : (0:ℝ) < r := by positivity
  have hp := zero_lt_one.trans_le h
  have j : (1:ℝ) ≤ logFactor r := by exact_mod_cast logFactor_pos _
  have k : (1:ℝ) ≤ A := by exact_mod_cast c
  have z : (q:ℝ) ≤ g+3*(A:ℝ)*logFactor r := by exact_mod_cast b
  have s : (t:ℝ)/(Real.sqrt r*H) ≤ 12*Real.sqrt r/H * logFactor r := by
    rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,
      show 12*Real.sqrt r*logFactor r/H*(Real.sqrt r*H) = 12*r*logFactor r by
        field_simp
        rw [Real.sq_sqrt rp.le]]
    exact_mod_cast w
  have i : (A:ℝ) ≤ A*H*logFactor r :=
    (le_mul_of_one_le_right (by positivity) h).trans (le_mul_of_one_le_right (by positivity) j)
  have u := mul_le_mul_of_nonneg_right z hp.le
  have v := le_mul_of_one_le_right (show (0:ℝ) ≤ q by positivity) h
  have e := le_mul_of_one_le_right (show (0:ℝ) ≤ g*H by positivity) j
  linarith only [k,i,u,v,e,s]

def slot (v M g : ℕ) := M*v^9 + g*(v^21/M)
def tilt (v M : ℕ) := (v:ℝ)^9/M

theorem tilt_one (p : 0 < M) (b : M ≤ v^9) : 1 ≤ tilt v M := by
  unfold tilt
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast b

theorem slot_scale (p : 0 < v) (z : 0 < M) (b : M ≤ v^9)
    (a : r ≤ v^12) (d : A*v^12 ≤ M^2) :
    (A:ℝ)*tilt v M*r ≤ M*(v:ℝ)^9 ∧
      (g:ℝ)*tilt v M*r ≤ 2*g*↑(v^21/M:ℕ) ∧
      Real.sqrt r/tilt v M*r ≤ M*(v:ℝ)^9 := by
  have k : (r:ℝ) ≤ (v:ℝ)^12 := by exact_mod_cast a
  have s : Real.sqrt r ≤ (v:ℝ)^6 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,k.trans_eq (by ring)⟩
  unfold tilt
  constructor
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have e : (A:ℝ)*r ≤ (M:ℝ)^2 := by exact_mod_cast (Nat.mul_le_mul_left A a).trans d
    exact (show (A:ℝ)*v^9*r=A*r*(v:ℝ)^9 by ring).trans_le
      ((mul_le_mul_of_nonneg_right e (by positivity)).trans_eq (by ring))
  constructor
  · have u := b.trans (Nat.pow_le_pow_right p (by decide : 9 ≤ 21))
    have w : M ≤ v^21/M*M := Nat.le_mul_of_pos_left _ (Nat.div_pos u z)
    have y : v^21 ≤ 2*(v^21/M)*M := by
      have l := Nat.mod_add_div (v^21) M
      rw [Nat.mul_comm M] at l
      rw [mul_assoc]
      have := Nat.mod_lt (v^21) z
      omega
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_left (g*v^9) a).trans
      ((show g*v^9*v^12=g*v^21 by ring).trans_le
        ((Nat.mul_le_mul_left _ y).trans_eq (by ring : g*(2*(v^21/M)*M) = 2*g*(v^21/M)*M)))
  · rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right s (by positivity : (0:ℝ) ≤ M)) k
      (by positivity) (by positivity)).trans_eq (by ring)

/-! Clamp only the accounting parameter to compensate for the terminal and partial batches. -/
def allot (v t j : ℕ) := min (v^9) (max (v^j) t)

theorem allot_le (v t j : ℕ) : allot v t j ≤ v^9 := min_le_left _ _

theorem allot_ge (h : 0 < v) (j : ℕ) (l : j ≤ 9) (t : ℕ) : v^j ≤ allot v t j :=
  le_min (Nat.pow_le_pow_right h l) (le_max_left _ _)

theorem allot_pos (h : 0 < v) {j : ℕ} (l : j ≤ 9) (t : ℕ) : 0 < allot v t j :=
  (pow_pos h j).trans_le (allot_ge h j l t)

theorem slot_low (h : 0 < v) {j : ℕ} (a : 3 ≤ j) (b : j ≤ 9) (t g : ℕ) :
    v^12 ≤ slot v (allot v t j) g := by
  have y := (Nat.pow_le_pow_right h a).trans (allot_ge h j b t)
  exact (show v^12 = v^3*v^9 by ring).trans_le
    ((Nat.mul_le_mul_right (v^9) y).trans (Nat.le_add_right _ _))

theorem cube_allot (h : 0 < v) (a : r ≤ v^12) (t : ℕ) :
    cubefloor r * v^12 ≤ allot v t 8 ^ 2 := by
  have y : cubefloor r ≤ v^4 := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    ((cubic_le _).trans (a.trans_eq (by ring)))
  exact (Nat.mul_le_mul_right _ y).trans ((show v^4*v^12 = (v^8)^2 by ring).trans_le
    (Nat.pow_le_pow_left (allot_ge h 8 (by decide) t) 2))

theorem single_allot (h : 0 < v) (t : ℕ) : 1*v^12 ≤ allot v t 6 ^ 2 :=
  (show 1*v^12 = (v^6)^2 by ring).trans_le
    (Nat.pow_le_pow_left (allot_ge h 6 (by decide) t) 2)

end NR53.Ordinary.Route
