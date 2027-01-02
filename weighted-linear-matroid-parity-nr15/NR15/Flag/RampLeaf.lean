import NR15.Flag.RampCash
import NR15.Flag.CascadeSolve
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

open Ridge
variable {X Y₀ : Debt.Rule} {α β M₀ : ℕ}
    {T T' : Tape F} {T₁ : ℕ → Station.Node F N} {D₁ : ℕ → Stroke F N}
    {δ : ℝ}

variable {a₀ a₁ b₀ b₁ ξ ξ₁ : Mix.Shelf} {H P Q : Mix.Reg F N}
    {G : Grid F} {B₀ : Mix.Form F N}

variable {D₂ : ℕ → Stroke F N} {T₂ : ℕ → Station.Node F N}
    {T'' : Tape F} {u : ℕ}
    (z : Chamber.Means δ p K R h S L J l)
local notation "cells₀" => (Ridge.rows p q false)
local notation "cap₀" => (S*h)
local notation "units₀" => (units K R h p q)
local notation "account₀" => (account K R h p q)
local notation "cash₀" => (cash δ K R h S L p q)
local notation "price₀" => (price δ K R h S L p q)
local notation "toll₀" => (toll δ K R h S L p q)


theorem unit_step (a : Ridge.under p q q₀) (w : k < Ridge.width q₀) :
    Ridge.labour K R h p q₀ ≤ units₀ X (Ridge.start p q₀+k) 1 := by
  have h₀ : h*Ridge.rows p q₀ false ≤ h*cells₀ := Nat.mul_le_mul_left h a.monotone
  unfold units area band Debt.use Ridge.labour
  simp only [sum_range_one,add_zero,Ridge.located a w,mul_one]
  omega

include z
theorem leaf (a : Ridge.under p q q₀) (w : k < Ridge.width q₀) :
    Chamber.due δ K R h S L p q₀ ≤ price₀ X u (Ridge.start p q₀+k) 1 := by
  have v : Chamber.due δ K R h S L p q₀ ≤ cash₀ X (Ridge.start p q₀+k) 1 := by
    unfold Chamber.due cash Replay.fee
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (Replay.factor_ge z.power z.top z.len))
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (unit_step a w)))
  apply v.trans
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact le_mul_of_one_le_left (cash_nonneg z) (by linarith [Nat.cast_nonneg (α:=ℝ) u])

end NR15.Flag.Aux.Ramp
