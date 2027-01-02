import NR15.Band.Single

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Band


open NR53 Real NR15.Root
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {N R G W i j k h L m n r a b c v w : ℕ} {g l z η x y p ε δ τ ρ : ℝ}

open Short (Sizes level)
variable {h₀ : Case R G z η}
open WP
variable {D : Root.Port.Factors F}
open Root.Port (width)
open Gate

variable {s : Setup N R G h z η δ}

namespace Setup
variable (e : Setup N R G h z η δ)
include e

theorem whole (f : Fits R z D) (v : R ≤ G^5) :
    (N:ℝ)+1 ≤ Rebase.rebuild (plan N R G h) (rebuild R h δ) ∧
    Panel.FlatPrice (R,R,R,width D) δ 5 N R (Rebase.rebuild (plan N R G h) (rebuild R h δ)) := by
  have b₁ : Sizes R 1 R := ⟨Nat.zero_lt_of_lt e.pos,⟨zero_le_one,le_rfl⟩,
    by rw [rpow_one],by rw [rpow_one];linarith⟩
  have b₂ := (e.late v).1
  have b₃ : (width D:ℝ) ≤ (R:ℝ)^(1/2:ℝ) := by rw [← b₂];exact f
  have y := direct_tile e.pos e.slack h b₁ square (by norm_num) ⟨by norm_num,by norm_num⟩ b₃
  have p := e.fx
  have t₁ : (1:ℝ) ≤ N := by exact_mod_cast e.positive
  have t₂ := (Short.radix e.pos).le
  change (N:ℝ)+1 ≤ N*R*rebuild R h δ ∧
    Panel.FlatPrice (R,R,R,width D) δ 5 N R (N*R*rebuild R h δ)
  constructor
  · have t₃ := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N)
      (one_le_mul_of_one_le_of_one_le t₂ p)
    unfold rebuild
    linarith only [t₁,t₃]
  refine flat (L:=1) y (Nat.zero_lt_of_lt e.pos)
    (by omega) (by omega) e.fit (by omega) (by omega) (by positivity) ?_
  rw [rpow_two,rebuild]
  linarith only [show 0 ≤ (N:ℝ)*(R:ℝ)^2*factor R h δ by positivity]

end Setup

def squareCost (m n : ℕ) := (m:ℝ)^2 + m * √(m:ℝ)*n

theorem reach (hm : 1 < m) (hn : 0 < n) (y : n ≤ m^5) :
    Short.width m n ≤ 5 := by
  rw [Short.width,max_le_iff]
  refine ⟨by norm_num,?_⟩
  rw [← rpow_le_rpow_left_iff (Short.radix hm),Short.pow_level hm hn,
    show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,rpow_natCast]
  exact_mod_cast y

theorem kernel (hm : 1 < m) (hn : 0 < n) :
    (m:ℝ)^(U 1 1 (Short.width m n)) ≤ squareCost m n := by
  have y := rpow_le_rpow_of_exponent_le (Short.radix hm).le
    (tall (show 1/2 ≤ Short.width m n from le_max_left ..))
  have t : (0:ℝ) < m := by positivity
  refine y.trans ?_
  rw [rpow_add t,Short.pow_width hm hn,show (3:ℝ)/2 = 1+1/2 by norm_num,rpow_add t,
    rpow_one,←sqrt_eq_rpow,mul_max_of_nonneg _ _ (by positivity),max_le_iff,squareCost]
  refine ⟨?_,le_add_of_nonneg_left (by positivity)⟩
  rw [mul_assoc,mul_self_sqrt t.le,←sq]
  exact le_add_of_nonneg_right (by positivity)

theorem localTile (e : Setup N R G h z η δ) (t : 0 < n) (b : n ≤ 2*R) :
    let m := tile R G
    Batch.Tile δ 5 (m,m,m,n) 1 1 (Short.width m n) (squareCost m n*factor R h δ) := by
  let m := tile R G
  have hm : 1 < m := e.many.1
  have q := e.capped e.diag
  have k₁ : 0 < m := by omega
  have x₁ : (m:ℝ) ≤ (m:ℝ)^(1:ℝ) := by rw [rpow_one]
  have y := reach hm t (b.trans e.many.2)
  refine ⟨k₁,k₁,k₁,⟨zero_le_one,by norm_num,x₁⟩,⟨zero_le_one,by norm_num,x₁⟩,
    ⟨le_trans (by norm_num) (le_max_left ..),by simpa using y,Short.width_fit hm t⟩,?_,?_⟩
  · change (m:ℝ)^(U 1 1 (Short.width m n) + δ) ≤ _
    rw [rpow_add (by positivity : (0:ℝ)<m)]
    exact mul_le_mul (kernel hm t)
      ((rpow_le_rpow (by positivity) (Nat.cast_le.mpr q) e.slack.le).trans (factor_pw e.pos e.slack h))
      (by positivity) (by unfold squareCost; positivity)
  have y₁ : 1 ≤ squareCost m n := by
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast k₁
    exact le_trans (one_le_pow₀ h₁) (le_add_of_nonneg_right (by positivity))
  exact ((Nat.cast_le.mpr (logFactor_mono q)).trans (factor_log e.pos e.slack h)).trans
    (le_mul_of_one_le_left (zero_le_one.trans e.fx) y₁)


end NR15.Band
