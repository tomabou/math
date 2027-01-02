import NR15.Flag.RampPass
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

def units (K R h : ℕ) (p : Level.Sound N x) (q : Fold.Slot x) (X : Debt.Rule) (o t : ℕ) :=
  h*Ridge.rows p q false*t + area K R p q o t + account K R h p q X o t

def cash (δ : ℝ) (K R h S L : ℕ) (p : Level.Sound N x) (q : Fold.Slot x)
    (X : Debt.Rule) (o t : ℕ) :=
  Replay.fee δ (S*h) L (4*S*S*units K R h p q X o t)

def price (δ : ℝ) (K R h S L : ℕ) (p : Level.Sound N x) (q : Fold.Slot x)
    (X : Debt.Rule) (u o t : ℕ) :=
  1 + 4*((u:ℝ)+1)*cash δ K R h S L p q X o t

def toll (δ : ℝ) (K R h S L : ℕ) (p : Level.Sound N x) (q : Fold.Slot x)
    (X : Debt.Rule) (o t n : ℕ) :=
  let α := area K R p q o (t+n)
  let β := Debt.value X α (K*h) o t
  Replay.fee δ (S*h) L (Cloth.bill S t (Ridge.rows p q false) α β)

local notation "cells₀" => (Ridge.rows p q false)
local notation "cap₀" => (S*h)
local notation "units₀" => (units K R h p q)
local notation "account₀" => (account K R h p q)
local notation "cash₀" => (cash δ K R h S L p q)
local notation "price₀" => (price δ K R h S L p q)
local notation "toll₀" => (toll δ K R h S L p q)

theorem units_add (a : Debt.Map X Y₀ o o t) :
    units₀ Y₀ o t + units₀ X (o+t) n ≤ units₀ X o (t+n) := by
  unfold units
  rw [Nat.mul_add,area_add]
  have f : account₀ Y₀ o t ≤ account₀ X o t := account_more a
  have g : account₀ X o t + account₀ X (o+t) n ≤ account₀ X o (t+n) := account_add
  omega

include z
theorem toll_le (a : Debt.Map X Y₀ o o t) (w : 0 < n) :
    toll₀ Y₀ o t n ≤ cash₀ X o (t+n) := by
  unfold toll cash
  dsimp only [Replay.fee]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (Replay.factor_ge z.power z.top z.len))
  apply Nat.cast_le.mpr
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul
  · unfold Cloth.factor
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    have k := Nat.mul_le_mul_left cells₀ (show t+1 ≤ t+n by omega)
    exact k.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ z.depth))
  exact (a.le _ _).trans account_first

theorem cash_add (a : Debt.Map X Y₀ o o t) :
    cash₀ Y₀ o t + cash₀ X (o+t) n ≤ cash₀ X o (t+n) := by
  unfold cash Replay.fee
  rw [← mul_add,← Nat.cast_add,← Nat.mul_add,← Nat.mul_add]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (units_add a))))
    (zero_le_one.trans (Replay.factor_ge z.power z.top z.len))

theorem toll_ge (c : Bool) :
    (S*Ridge.rows p q c : ℕ) ≤ toll₀ X o t n := by
  apply Replay.fee_ge z.power z.top z.len
  apply Nat.mul_le_mul z.scale.factor
  exact ((Ridge.large p q c).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem toll_one : 1 ≤ toll₀ X o t n := by
  rw [← Nat.cast_one (R:=ℝ)]
  exact (Nat.cast_le.mpr (Nat.mul_pos z.scale.pos (Ridge.rows_pos p q false))).trans
    (toll_ge z false)

theorem cash_nonneg : 0 ≤ cash₀ X o t :=
  mul_nonneg (zero_le_one.trans (Replay.factor_ge z.power z.top z.len))
    (Nat.cast_nonneg _)

theorem price_one : 1 ≤ price₀ X u o t :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (cash_nonneg z))

theorem price_fork (a : Debt.Map X Y₀ o o t) (w : 0 < n) :
    1 + price₀ Y₀ u o t + toll₀ Y₀ o t n + price₀ X u (o+t) n ≤
      price₀ X (u+1) o (t+n) := by
  have k : 1 ≤ toll₀ Y₀ o t n := toll_one z
  have f := toll_le (q:=q) z a w
  have s := mul_le_mul_of_nonneg_left (cash_add (n:=n) (q:=q) z a)
    (show 0 ≤ 4*((u:ℝ)+1) by positivity)
  unfold price
  push_cast
  linarith

end NR15.Flag.Aux.Ramp
