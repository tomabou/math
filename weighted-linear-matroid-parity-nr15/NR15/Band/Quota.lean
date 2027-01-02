import NR15.Band.Rounds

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
variable {D' : Root.Port.Factors F} {P : Finset ℕ}
open Horizon (cash pledge)


def need (R G j : ℕ) := if G^5 < R then R else j
def weight (R G W j : ℕ) := (R:ℝ)*√(G:ℝ) + √(R:ℝ)*((W:ℝ)+j)
def allowance (R G W : ℕ) (η : ℝ) :=
  (R:ℝ)*(R:ℝ)^η ≤ (R:ℝ)*√(G:ℝ) + √(R:ℝ)*W
def extraRate (N R h : ℕ) (δ : ℝ) := ((h:ℝ)+1)^2 * N * factor R h δ
def totalPrice (N R G h : ℕ) (δ : ℝ) (k W j : ℕ) :=
  10000000000000000000000 * (k+1:ℝ) * extraRate N R h δ * weight R G W j

theorem regular_price (hr : 1 < R) (hg : 0 < G) :
    (R:ℝ)^(level R G/2) = √(G:ℝ) := by
  rw [div_eq_mul_one_div,rpow_mul (by positivity),Short.pow_level hr hg,sqrt_eq_rpow]

theorem ordinary_allowed (hr : 1 < R) (hg : 0 < G) :
    allowance R G 0 (level R G/2) := by
  simp [allowance,regular_price hr hg]

theorem light_allowed (hr : 1 < R) (hg : 0 < G) (hw : 0 < W) :
    allowance R G W (Short.price (level R G) (Short.width R W)-2) := by
  have r : (0:ℝ) < R := by positivity
  apply le_of_mul_le_mul_left _ r
  have t := Short.pow_price hr hg hw
  let p := Short.price (level R G) (Short.width R W)
  have a : (R:ℝ)^2*(R:ℝ)^(p-2) = (R:ℝ)^p := by
    rw [← rpow_two,← rpow_add r,add_sub_cancel]
  change (R:ℝ)*(R* (R:ℝ)^(p-2)) ≤ _
  linarith only [a,t]

namespace Setup
variable (e : Setup N R G h z η δ)
include e

theorem supply (x : G^5 < R → j = 0) (y : allowance R G W η) :
    ((R:ℝ)+j)*(R:ℝ)^η ≤ weight R G W j := by
  have c : (j:ℝ)*(R:ℝ)^η ≤ √(R:ℝ)*j := by
    rcases lt_or_ge (G^5) R with u|u
    · simp [x u]
    rw [(e.late u).2,regular_price e.pos e.rounds,mul_comm]
    exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr e.le)) (by positivity)
  unfold weight
  unfold allowance at y
  linarith only [c,y]

theorem batch {t : ℕ} (s₀ : t ≤ k*G) (s₁ : n ≤ k*N*(R+j)) (s₂ : i ≤ k*need R G j) :
    (50*(N:ℝ)*R + (1100*t*base N R G + 10*((n:ℝ)+i*N))) ≤
      18000 * ((k:ℝ)+1)*N*(R+j:ℝ) := by
  have b : need R G j ≤ R+j := by unfold need;split <;> omega
  have t₁ : t * base N R G ≤ k*(16*N*R) := by
    refine (Nat.mul_le_mul_right _ s₀).trans ?_
    rw [mul_assoc];exact Nat.mul_le_mul_left _ e.upper
  have v : (i:ℝ)*N ≤ k*((R:ℝ)+j)*N :=
    by exact_mod_cast Nat.mul_le_mul_right N (s₂.trans (Nat.mul_le_mul_left k b))
  have q := Nat.cast_le (α:=ℝ) |>.mpr t₁
  have z₁ := Nat.cast_le (α:=ℝ) |>.mpr s₁
  push_cast at q z₁
  linarith only [v,q,z₁,show 0 ≤ (k:ℝ)*N*j by positivity,show 0 ≤ (N:ℝ)*j by positivity,
    show 0 ≤ (N:ℝ)*R by positivity,show 0 ≤ (k:ℝ)*N*R by positivity]

end Setup


end NR15.Band
