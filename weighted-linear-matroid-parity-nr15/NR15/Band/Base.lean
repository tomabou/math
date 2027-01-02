import NR15.Band.Select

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

def base (N R G : ℕ) := N * ordinary R G * splits R G * splits R G

theorem base_eq : Horizon.baseline (plan N R G h) = base N R G := rfl
theorem segments_eq : Census.segments (plan N R G h) = 3*splits R G+1 := rfl
theorem overhead_eq : Track.overhead (plan N R G h) = N*(3*splits R G+1+2)+1 := rfl

namespace Setup
variable (e : Setup N R G h z η δ)
include e
theorem tiny : 0 < ordinary R G :=
  Short.slice_pos (Nat.zero_lt_of_lt e.pos) (Nat.mul_pos e.rounds (pow_pos e.setup _))

theorem span_le : N*splits R G ≤ base N R G := by
  exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right N e.tiny).trans
    (Nat.le_mul_of_pos_right _ e.setup))

theorem n_le : N ≤ base N R G := (Nat.le_mul_of_pos_right _ e.setup).trans e.span_le

theorem l_le : splits R G ≤ base N R G :=
  (Nat.le_mul_of_pos_left _ e.positive).trans e.span_le

theorem upper : G*base N R G ≤ 16*N*R := by
  unfold base
  linarith only [Nat.mul_le_mul_left N e.chunk]

theorem lower' : N*R ≤ 2*G*base N R G := by
  unfold base
  linarith only [Nat.mul_le_mul_left N e.cover]

theorem block_le : G*splits R G*block R G ≤ 16*R := by
  rcases le_or_gt (G*splits R G) R with t|t
  · exact (div_le t).trans (by omega)
  rw [block,Short.slice,ite_eq_left t,mul_one]
  exact (Nat.mul_le_mul_left G (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
    ((Nat.le_mul_of_pos_right _ e.tiny).trans e.chunk)

theorem regular :
    Track.regular (kit N R G h) ≤ 1000*base N R G := by
  change (3*splits R G + 1) * (N + 1 + 5*N*block R G) +
      (N * (2*piece R G) + R * (2*piece N G)) ≤ _
  have a : splits R G*(N*block R G) ≤ 32*base N R G := by
    apply Nat.le_of_mul_le_mul_left _ e.rounds
    linarith only [Nat.mul_le_mul_left N e.block_le,e.lower']
  have b := (Nat.mul_le_mul_right (N*block R G) e.setup)
  have c : N*piece R G ≤ 2*base N R G := by
    apply Nat.le_of_mul_le_mul_left _ e.rounds
    have p : G*piece R G ≤ R := div_le e.le
    linarith only [e.lower',Nat.mul_le_mul_left N p]
  have d : R*piece N G ≤ 2*base N R G := by
    apply Nat.le_of_mul_le_mul_left _ e.rounds
    have p : G*piece N G ≤ N := div_le (e.le.trans e.fit)
    linarith only [e.lower',Nat.mul_le_mul_left R p]
  linarith only [e.span_le,e.n_le,e.l_le,e.positive,a,b,c,d]

theorem overhead : Track.overhead (plan N R G h) ≤ 7*base N R G := by
  rw [overhead_eq]
  linarith only [e.span_le,e.n_le,e.positive]

end Setup


end NR15.Band
