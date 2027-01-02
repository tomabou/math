import NR15.Horizon.Cover

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}
variable {g₀ : Horizon.Frame u b c D D' t a₁} {z : Alight.Result} {z₁ : ℝ}

namespace Horizon
variable {g : Prepared u b c D D' t a₁ d sens x₀ δ k τ}
  {r₁ : j ≤ tests t + 1} {w₁ : Archive b D a}
  {p₀ : Complete (part b c a₁ j) D' z}
theorem bounded_trials (q : Ruled p T P i r₀) :
    WP.volume T (span u) ≤ rent u b a.1 + 2 * tax u t := by
  obtain ⟨_,v,o,rt,H,h,_⟩ := q
  have m : Mask (cols b ∩ rows b) (transit b) := by
    rw [inter_eq_left.mpr (Gate.sub b)];exact fun _ => tr_iff
  obtain ⟨s,z,_⟩ := h.finals m
  have bound (β : Bool) : (T β).card ≤
      2*(units b a.1 β).card + 2*(Gather.chargeAt t β).card := by
    have g := h.charge s z β
    rw [p.units,Gather.extra_eq] at g
    exact le_trans (Nat.le_add_right ..) g
  have y := Nat.add_le_add (Nat.mul_le_mul_right (span u false) (bound false))
      (Nat.mul_le_mul_right (span u true) (bound true))
  unfold rent tax WP.volume;linarith only [y]

theorem Trial.force (v : Trial g r₁ w₁ p₀ T P i r₀) :
    WP.volume T (span u) ≤ value u b D a.1 + 3 * credit u a₁ j := by
  have y := bounded_trials v
  have s := past w₁ (g.adds r₁) (g.actual r₁) p₀ g.rates.frame.short
  have q := g.due r₁
  dsimp only [value,look,labels] at s y ⊢
  omega

theorem Trial.pay (v : Trial g r₁ w₁ p₀ T P i r₀) :
    ∃ m, After u c D' t P (report b c D' a₁ j z r₀ u) i m ∧
      m + WP.volume T (span u) ≤
        value u b D a.1 + 3 * credit u a₁ j + (5*P.card+1)*tall u := by
  have y := v.force
  cases i
  · exact ⟨0,fun _ e => (Nat.zero_ne_add_one _ e).elim,by omega⟩
  exact ⟨_,v.success,by omega⟩
end Horizon

end NR15.Gate
