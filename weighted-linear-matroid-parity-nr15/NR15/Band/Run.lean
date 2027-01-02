import NR15.Band.Entries
import NR15.Band.Delivery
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


def marginal (N R G h : ℕ) (δ : ℝ) := if G^5 < R then 0 else pivot N R h δ
def budget (N R G h : ℕ) (δ η : ℝ) (t n i : ℕ) :=
  (1100*t*base N R G + 10*((n:ℝ)+i*N))*value h (rate R h δ η) +
    2*i*marginal N R G h δ

theorem budget_add {t t' n' i' : ℕ} :
    budget N R G h δ η (t+t') (n+n') (i+i') =
    budget N R G h δ η t n i + budget N R G h δ η t' n' i' := by
  unfold budget;push_cast;ring

namespace Setup
variable (e : Setup N R G h z η δ)
include e

theorem val : 0 ≤ value h (rate R h δ η) := zero_le_one.trans (value_pos e.one h)

theorem votes : 0 ≤ marginal N R G h δ := by
  rw [marginal];split
  · exact le_rfl
  exact e.piv _

theorem segment :
    (Census.segments (plan N R G h):ℝ)+1 ≤
    5 * base N R G * value h (rate R h δ η) := by
  have t : Census.segments (plan N R G h)+1 ≤ 5*base N R G := by
    rw [segments_eq];have := e.l_le;have := e.positive;have := e.n_le;omega
  have u := Nat.cast_le (α:=ℝ) |>.mpr t
  push_cast at u
  linarith only [u,e.coins (base N R G)]

theorem amort (f : Fits R z D) (f' : Fits R z D') (n i : ℕ) :
    Rebase.fee (plan N R G h) (mode R G) D D' (fee N R G h δ η) (pivot N R h δ)
        (rebuild R h δ) n i ≤
      (13*base N R G + ((n:ℝ)+i*N)) * value h (rate R h δ η) + 2*i*marginal N R G h δ := by
  simp only [Rebase.fee,show Rebase.low (mode R G) = light R G by rfl,light,
    decide_eq_true_eq,marginal]
  split
  · have v := e.val
    linarith only [e.basic,
      show 0 ≤ (11*base N R G+(n:ℝ)+i*N)*value h (rate R h δ η) by positivity]
  next u =>
    have t := le_of_not_gt u
    have h₁ := e.space t (n+i*N)
    push_cast at h₁
    rw [Rebase.update,Rebase.price]
    change _ + _ + _ + Rebase.roomCost (plan N R G h) (n+i*N) _ +
       (Rebase.delivery _ _ _ _:ℝ) ≤ _
    linarith only [e.segment,e.basic,h₁,e.ship t f f' i]

end Setup


end NR15.Band
