import NR15.Root.FareBasis

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fare
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}

variable {L : ℕ}
open Board.Phase (viable)

variable (b : Basis N Q R g G H ε) (w : Peak R g W)
def grow (R g W n : ℕ) := if g^8 < R then max W n else W
def Within (R g W n : ℕ) := viable R g n ∧ (g^8 < R → n ≤ W)

include w
theorem Peak.next (x : viable R g n) : Peak R g (grow R g W n) := by
  unfold grow;split
  next t =>
    refine ⟨w.pos.trans_le (le_max_left ..),?_⟩
    intro _
    rcases le_total W n with p|p
    · rw [max_eq_right p];exact x.early t
    rw [max_eq_left p];exact w.small t
  exact w

omit w
theorem current (x : viable R g n) : Within R g (grow R g W n) n :=
  ⟨x,fun d => by simp [grow,d]⟩
theorem before (x : Within R g W m) : Within R g (grow R g W n) m :=
  ⟨x.1,fun d => (x.2 d).trans (by simp [grow,d])⟩
theorem grew : W ≤ grow R g W n := by unfold grow; split <;> simp

include b w
theorem Basis.fits (x : Within R g W (Port.width D)) : Band.Fits Q (power Q R g W) D := by
  unfold Fits power;split
  next t => exact (Nat.cast_le.mpr (x.2 t)).trans (Short.width_fit b.posQ w.pos)
  next t =>
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by
      exact_mod_cast (x.1.other (not_lt.mp t)).trans ((Nat.le_succ _).trans b.extra))
theorem Basis.mono (u : W ≤ W') : exponent Q R g G W ≤ exponent Q R g G W' := by
  unfold exponent;split
  · have l : Short.width Q W ≤ Short.width Q W' := by
      rw [← Real.rpow_le_rpow_left_iff (Short.radix b.posQ),Short.pow_width b.posQ w.pos,
        Short.pow_width b.posQ (w.pos.trans_le u)]
      exact max_le_max le_rfl (Nat.cast_le.mpr u)
    exact sub_le_sub (max_le_max le_rfl (add_le_add le_rfl l)) le_rfl
  exact le_rfl

end NR15.Root.Fare
