import NR15.Band.Kit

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
variable (s : Setup N R G h z η δ)
include s

theorem rates (f : Fits R z D) : Gate.Rates (plan N R G h) D δ 5 (rate R h δ η) := by
  refine ⟨⟨s.setup,s.fits,s.fit,s.narrow.pos,s.one⟩,s.heap,s.small,rfl,rfl,
    1,1-level R G-2*exponent R G,z,?_⟩
  have g : Sizes R 1 R := ⟨Nat.zero_lt_of_lt s.pos,⟨zero_le_one,le_rfl⟩,
    by rw [rpow_one],by rw [rpow_one];linarith⟩
  refine priced_tile s.pos s.slack s.plot.pos h g s.narrow
    (by linarith only [s.plot.ordinary]) ⟨s.plot.width,s.plot.unit⟩ f ?_
  change (R:ℝ)*ordinary R G*rate R h δ η ≤ 32*R*ordinary R G*rate R h δ η
  have := s.one
  gcongr
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem quoted (f : Fits R z D) :
    Alight.Quoted (fees N R G h) D δ 5 (rate R h δ η) := by
  have y := larger s.rounds s.le s.fit
  have d₀ := y.1.trans y.2
  refine ⟨s.one,s.heap,?_,?_,?_⟩
  · refine ⟨1-level R G,1-level R G-exponent R G,z,_,?_,le_rfl⟩
    exact priced_tile s.pos s.slack s.plot.pos h s.left s.right
      (by linarith only [s.plot.pointer]) ⟨s.plot.width,s.plot.unit⟩ f le_rfl
  · intro β;cases β
    · exact le_rfl
    exact y.1
  intro β
  cases β
  · exact d₀.trans (by change N ≤ 4*N;omega)
  exact y.2.trans (by change N ≤ 4*N;omega)

theorem floor : 4*(N:ℝ)+1 ≤ fee N R G h δ η := by
  have p : (1:ℝ) ≤ N := by exact_mod_cast s.positive
  have v₁ : (1:ℝ) ≤ ordinary R G := by exact_mod_cast s.narrow.pos
  have v₂ : (1:ℝ) ≤ splits R G := by exact_mod_cast s.setup
  have y := s.one
  have f₁ : (1:ℝ) ≤ ordinary R G * splits R G * rate R h δ η :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le v₁ v₂) y
  unfold fee
  linarith only [p,mul_le_mul_of_nonneg_left f₁ (Nat.cast_nonneg (α:=ℝ) N)]

end Setup


end NR15.Band
