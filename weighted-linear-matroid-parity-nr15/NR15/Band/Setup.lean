import NR15.Band.Width

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Band


open NR53 Real NR15.Root
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {N R G W i j k h L m n r a b c v w : ℕ} {g l z η x y p ε δ τ ρ : ℝ}


def splits (R G : ℕ) := if G^5 < R then Short.splitCount G else major R G
def exponent (R G : ℕ) := if G^5 < R then Short.ell (Short.level R G) else ell (Short.level R G)
def ordinary (R G : ℕ) := Short.slice R (G * (splits R G)^2)
def block (R G : ℕ) := Short.slice R (G * splits R G)
def tile (R G : ℕ) := Short.slice R (splits R G)
def piece (R G : ℕ) := Short.slice R G

structure Case (R G : ℕ) (z η : ℝ) : Prop where
  large : 2^20 ≤ R
  rounds : 0 < G
  le : G ≤ R
  early : G^5 < R → Short.Chart (Short.level R G) z (2+η)
  late : R ≤ G^5 → z = 1/2 ∧ η = Short.level R G/2

namespace Case
variable (h₀ : Case R G z η)
include h₀
theorem pos : 1 < R := by have := h₀.large;omega

theorem plot : Plot (Short.level R G) (exponent R G) z η := by
  unfold exponent
  split
  · next y =>
      have v := h₀.early y
      have e := short v (by linarith [v.internal,v.low])
      rwa [show 2+η-2 = η by ring] at e
  next y =>
    obtain ⟨rfl,rfl⟩ := h₀.late (le_of_not_gt y)
    exact wide (Short.level_pos h₀.pos h₀.rounds) (level_le h₀.pos h₀.rounds h₀.le)

theorem bounds :
    (R:ℝ)^exponent R G ≤ splits R G ∧
    (splits R G:ℝ) ≤ 4*(R:ℝ)^exponent R G := by
  unfold splits exponent
  split
  · exact Short.splits h₀.pos h₀.rounds
  exact major_ok h₀.pos h₀.rounds h₀.le

theorem setup : 0 < splits R G :=
  by exact_mod_cast (rpow_pos_of_pos (by exact_mod_cast (Nat.zero_lt_of_lt h₀.pos) : (0:ℝ) < R)
    _).trans_le h₀.bounds.1

theorem small : splits R G * splits R G ≤ 16*R := by
  have d := h₀.bounds.2
  have t := Real.rpow_le_rpow_of_exponent_le (Short.radix h₀.pos).le
    (show exponent R G + exponent R G ≤ 1 by linarith [h₀.plot.bounds.2.1])
  rw [rpow_add (by have := h₀.pos;positivity : (0:ℝ)<R),rpow_one] at t
  have e := mul_self_le_mul_self (by positivity) d
  exact_mod_cast (show (splits R G:ℝ) * splits R G ≤ 16*R by linarith only [t,e])

theorem fits : splits R G ≤ R := by
  have := h₀.large
  have := h₀.small
  by_contra! t
  nlinarith

end Case


end NR15.Band
