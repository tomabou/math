import NR15.Band.Shifts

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

namespace Setup
variable (e : Setup N R G h z η δ)
include e


theorem initial :
    Track.initialCost (plan N R G h) (rate R h δ η) ≤
      50 * N * R * value h (rate R h δ η) := by
  let u := plan N R G h
  have a : base N R G ≤ 16*N*R :=
    (Nat.le_mul_of_pos_left _ e.rounds).trans e.upper
  have x : (Census.segments u+1)*(Gate.tall u+1)+1 ≤ 11*N*R := by
    have l := e.fits
    have t : N ≤ N*R := Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt e.pos)
    have y : R ≤ N*R := Nat.le_mul_of_pos_left _ e.positive
    change (3*splits R G+1+1)*(N+1)+1 ≤ _
    linarith only [Nat.mul_le_mul_left N l,l,t,y,e.positive]
  have p : base N R G + 14*N*R ≤ 30*N*R := by linarith only [a]
  have q := e.stamp (base N R G + 14*N*R)
  have v := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr p)
    (zero_le_one.trans (value_pos e.one h))
  have t := Nat.cast_le (α:=ℝ) |>.mpr x
  have z₁ := e.coins (N*R)
  push_cast at t v q z₁
  change pledge (plan N R G h) _ (base N R G + 14*N*R) +
    (↑((Census.segments u+1)*(Gate.tall u+1)):ℝ)+1 ≤ _
  push_cast
  linarith only [v,q,t,z₁,show 0 ≤ (N:ℝ)*R by positivity]

theorem basic :
    Rebase.basic (plan N R G h) (fee N R G h δ η) ≤
      2 * base N R G * value h (rate R h δ η) := by
  have a : (3*splits R G + 1:ℝ) ≤ 4*splits R G := by
    have l : (1:ℝ) ≤ splits R G := by exact_mod_cast e.setup
    linarith only [l]
  have p : (1:ℝ) ≤ base N R G := by exact_mod_cast e.positive.trans_le e.n_le
  have t := e.one
  have q := mul_le_mul_of_nonneg_right a
    (show 0 ≤ 1000000000 * (N:ℝ)*ordinary R G*splits R G*rate R h δ η by positivity)
  have b := mul_le_mul_of_nonneg_left (value_wide e.one h) (Nat.cast_nonneg (α:=ℝ) (base N R G))
  have z₀ := e.coins (base N R G)
  rw [Rebase.basic,segments_eq,fee]
  push_cast
  have z₁ : 0 ≤ (base N R G:ℝ)*rate R h δ η := by positivity
  unfold base at b z₀ p z₁ ⊢
  push_cast at b z₀ p z₁ ⊢
  linarith only [q,b,p,z₀,z₁]

theorem search (f : Fits R z D) (P : Finset ℕ) (n : ℕ) :
    Track.search (plan N R G h) D P (rate R h δ η) n ≤
      (31 * base N R G + 5 * (n:ℝ) + 5 * P.card * N) * value h (rate R h δ η) := by
  unfold Track.search
  linarith only [e.spent f P n,e.extra]

end Setup
end NR15.Band
