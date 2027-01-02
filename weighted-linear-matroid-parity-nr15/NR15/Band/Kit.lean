import NR15.Band.Rates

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


def light (R G : ℕ) := decide (G^5 < R)
def pending (R G : ℕ) := if light R G then 0 else roof G
def size (R G : ℕ) := if light R G then tile R G else R
def mode (R G : ℕ) := Rebase.style (light R G) (pending R G) (tile R G) (R,size R G,size R G)
def plan (N R G h : ℕ) := spec N R (splits R G) h R (ordinary R G)
def fees (N R G h : ℕ) :=
  Alight.fees N R h R (piece R G) (block R G) (piece N G)
def kit (N R G h : ℕ) : Track.Kit := (plan N R G h,mode R G,fees N R G h)

def span (N R G : ℕ) := Bands.count N (splits R G)
def fee (N R G h : ℕ) (δ η : ℝ) :=
  1000000000 * (N:ℝ) * ordinary R G * splits R G * rate R h δ η
def pivot (N R h : ℕ) (δ : ℝ) := 1000000000 * (N:ℝ) * √(R:ℝ) * factor R h δ
def rebuild (R h : ℕ) (δ : ℝ) := 1000000000 * factor R h δ

def levels (N R G h : ℕ) (δ η : ℝ) : Track.Level :=
  ⟨span N R G,span R R G,R,fee N R G h δ η,pivot N R h δ,rebuild R h δ,rate R h δ η⟩

structure Setup (N R G h : ℕ) (z η δ : ℝ) : Prop extends Case R G z η where
  fit : R ≤ N
  height : (3*splits R G + 4)*N < 2^h
  slack : 0 < δ

def Fits (R : ℕ) (z : ℝ) (D : Root.Port.Factors F) := (width D:ℝ) ≤ (R:ℝ)^z

theorem larger (g₀ : 0 < G) (s : G ≤ R) (t : R ≤ N) :
    piece R G ≤ piece N G ∧ piece N G ≤ N := by
  have q : G ≤ N := s.trans t
  unfold piece Short.slice
  rw [ite_eq_right s.not_gt,ite_eq_right q.not_gt]
  exact ⟨Nat.div_le_div_right t,Nat.div_le_self _ _⟩

theorem span_bounds (v : 0 < splits R G) (h : splits R G ≤ N) :
    N ≤ splits R G * span N R G ∧ splits R G * span N R G ≤ 2*N := by
  rw [mul_comm]
  exact ⟨Bands.cover N v,Bands.modest v h⟩

namespace Setup
variable (e : Setup N R G h z η δ)
include e

theorem one : 1 ≤ rate R h δ η := rate_pos e.pos e.slack e.plot.pos _

theorem fx : 1 ≤ factor R h δ := factor_pos e.pos e.slack _

theorem positive : 0 < N := (Nat.zero_lt_of_lt e.pos).trans_le e.fit

theorem heap : (h:ℝ) ≤ rate R h δ η :=
  (factor_heap e.pos e.slack h).trans (rate_le e.pos e.slack e.plot.pos h)

theorem census : Census.Size N R (span N R G) (span R R G) (splits R G) :=
  ⟨e.fit,Nat.zero_lt_of_lt e.pos,e.setup,(span_bounds e.setup (e.fits.trans e.fit)).1,
    (span_bounds e.setup e.fits).1⟩

theorem admitted : (pending R G:ℝ) ≤ rate R h δ η := by
  have v := e.one
  unfold pending
  split
  · simp;linarith
  next y =>
    obtain ⟨_,q₁⟩ := e.late (le_of_not_gt (mt decide_eq_true y))
    have x₁ : (R:ℝ)^η = √(G:ℝ) := by
      rw [q₁,div_eq_mul_one_div,rpow_mul e.rpos.le,Short.pow_level e.pos e.rounds,
        ←sqrt_eq_rpow]
    rw [rate,x₁]
    exact (Short.roof_size G e.rounds).2.trans
      ((show 2*√(G:ℝ) ≤ 4096*√(G:ℝ) by gcongr;norm_num).trans
        (le_mul_of_one_le_right (by positivity) e.fx))

theorem context : Track.Context (kit N R G h) (levels N R G h δ η) :=
  ⟨e.census,rfl,rfl,rfl,e.height,e.admitted,e.one,by
    change 0 ≤ pivot N R h δ;unfold pivot;have := e.fx;positivity,by
    change 0 ≤ rebuild R h δ;unfold rebuild;have := e.fx;positivity⟩

end Setup


end NR15.Band
