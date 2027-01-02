import NR15.Band.Run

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


theorem attempt (f : Fits R z D) (P : Finset ℕ) (n : ℕ) :
    Track.search (plan N R G h) D P (rate R h δ η) n ≤
    budget N R G h δ η 1 n P.card := by
  have x := e.val
  have y := e.votes
  unfold budget;push_cast
  linarith only [e.search f P n,
    show 0 ≤ (1069*base N R G + 5 * (n:ℝ) + 5 * P.card * N) * value h (rate R h δ η) by positivity,
    show 0 ≤ (P.card:ℝ)*marginal N R G h δ by positivity]

theorem round (f : Fits R z D) (f' : Fits R z D') (P : Finset ℕ) (n : ℕ) :
    Track.search (plan N R G h) D P (rate R h δ η) n +
      Track.succeeding (kit N R G h) (levels N R G h δ η) D D' P n ≤
    budget N R G h δ η 1 n P.card := by
  have x := e.val
  unfold Track.succeeding budget
  simp only [levels,show Track.plan (kit N R G h) = plan N R G h by rfl,
    show Track.mode (kit N R G h) = mode R G by rfl]
  push_cast
  linarith only [e.search f P n,e.service,e.amort f f' n P.card,e.extra,
    show 0 ≤ (30*base N R G + 4 * (n:ℝ) + 4 * P.card * N) * value h (rate R h δ η) by positivity]

theorem budget_pos (t n i : ℕ) : 0 ≤ budget N R G h δ η t n i := by
  have a := e.val
  have b := e.votes
  unfold budget;positivity

theorem inc {t t' n' i' : ℕ} (a : t ≤ t') (b : n ≤ n') (c : i ≤ i') :
    budget N R G h δ η t n i ≤ budget N R G h δ η t' n' i' := by
  have q := e.val
  have v := e.votes
  unfold budget
  gcongr

end Setup
end NR15.Band
