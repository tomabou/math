import NR53.RackStart

/-! W.7. A common row ceiling for ordinary calls of different actual
dimensions. The width of the root and the threshold need not be powers
of the current number of rows. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Route
open Finset
variable {F : Type} [Field F] [DecidableEq F] {r m N k L : ℕ} {x : Input F} {u : Answer}
  {δ : ℝ} {I : Type*}

def multiplier (δ : ℝ) (m N : ℕ) :=
  (m:ℝ)^δ * N * (logFactor N:ℝ)^2

def upperTime (δ : ℝ) (m N : ℕ) := (m:ℝ)^((4:ℝ)/3) * multiplier δ m N

def middleTime (δ : ℝ) (m N g : ℕ) :=
  ((m:ℝ)^((7:ℝ)/6) + g * (m:ℝ)) * multiplier δ m N

def phaseTime (δ : ℝ) (m N : ℕ) := (m:ℝ)^((5:ℝ)/3) * multiplier δ m N

theorem multiplier_ge (p : 0 < m) (h : 0 ≤ δ) (N : ℕ) :
    (N:ℝ) ≤ multiplier δ m N := by
  have a : 1 ≤ (m:ℝ) := by exact_mod_cast p
  have b : 1 ≤ (logFactor N:ℝ) := by exact_mod_cast logFactor_pos N
  exact (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow a h)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ b))

omit [Field F] [DecidableEq F] in
theorem quota (h : 0 ≤ δ) (p : 0 < x.rows) (a : x.rows ≤ m) (b : spanSize x ≤ N) :
    (logFactor x.rows:ℝ) * oneRate (2+δ) x ≤ 25*x.rows * multiplier δ m N := by
  have t : (logFactor x.rows:ℝ) ≤ logFactor N :=
    Nat.cast_le.mpr (logFactor_mono ((Nat.le_add_right _ _).trans b))
  have l : (logFactor (spanSize x):ℝ) ≤ logFactor N :=
    Nat.cast_le.mpr (logFactor_mono b)
  have g := price_cover h p
  rw [show 2+δ-1 = (1:ℝ)+δ by ring,Real.rpow_add (by positivity),Real.rpow_one] at g
  apply (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)).trans
  calc
    _ ≤ (logFactor N:ℝ) * (25*((x.rows:ℝ)*(m:ℝ)^δ)*N*logFactor N) := by gcongr
    _ = _ := by unfold multiplier;ring

theorem proportional (p : 0 < r) (a : r ≤ m) (b : (L:ℝ) ≤ k*(m:ℝ)^((2:ℝ)/3)) :
    ∃ z : ℕ, cubefloor r ≤ z ∧ L ≤ 1*cubefloor r*z ∧
      (z:ℝ)*r ≤ 8*(2+(k:ℝ))*(m:ℝ)^((4:ℝ)/3) := by
  have mp := p.trans_le a
  let d := cubefloor r
  let z := d+L/d+1
  have b₁ : 0 < d := cubic_pos p
  have e : L/d*d ≤ L := Nat.div_mul_le_self _ _
  have f := Nat.mod_lt L b₁
  have j := Nat.mod_add_div L d
  rw [mul_comm d (L/d)] at j
  have le : L ≤ z*d := by simp only [z,add_mul,one_mul];omega
  have u : z*d ≤ 2*d^2+L := by
    have q : d ≤ d^2 := Nat.le_self_pow (by decide) _
    unfold z
    rw [add_mul,add_mul,one_mul,pow_two] at *
    omega
  refine ⟨z,by exact le_trans (Nat.le_add_right d (L/d)) (Nat.le_succ _),by rw [one_mul,mul_comm];exact le,?_⟩
  have r₁ : (d:ℝ)^2 ≤ (m:ℝ)^((2:ℝ)/3) := by
    have g : (d:ℝ) ≤ (m:ℝ)^((1:ℝ)/3) :=
      (cubic_rpow r).trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr a) (by norm_num))
    rw [show (2:ℝ)/3 = (1/3)*(2:ℕ) by norm_num,Real.rpow_mul_natCast (by positivity)]
    exact pow_le_pow_left₀ (by positivity) g _
  have s : (z:ℝ)*d ≤ 2*(d:ℝ)^2+L := by exact_mod_cast u
  have w : (z:ℝ)*d ≤ (2+(k:ℝ))*(m:ℝ)^((2:ℝ)/3) := by linarith
  have q : (r:ℝ) ≤ 8*(d:ℝ)^3 := by exact_mod_cast cubic_bound p
  calc
    _ ≤ (z:ℝ)*(8*(d:ℝ)^3) := by gcongr
    _ = 8*((z:ℝ)*d)*(d:ℝ)^2 := by ring
    _ ≤ 8*((2+(k:ℝ))*(m:ℝ)^((2:ℝ)/3))*(m:ℝ)^((2:ℝ)/3) := by gcongr
    _ = _ := by
      rw [mul_assoc,mul_assoc,← Real.rpow_add (by positivity)]
      ring_nf

end NR53.Ordinary.Route
