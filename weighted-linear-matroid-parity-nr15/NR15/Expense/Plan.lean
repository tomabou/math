import NR15.Probes.Search

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}
variable {opt : Option Test} {rep : ℕ → ℕ} {β : Bool}
variable {steps : ℕ → Level M} {cost : ℕ → Widths}

namespace Expense
open Root.Bands (count)
variable {N L M₀ Q w r₀' k₀ t₀ : ℕ} {τ : ℝ}


def spanAt (N Q : ℕ) : Widths := fun b => if b then N else Q
def batch (N w : ℕ) := N*w
def drift (L : ℕ) (τ : ℝ) := 128*L*τ
def allowance (N w : ℕ) (τ : ℝ) := 128*(batch N w)*τ
def price (N w : ℕ) (τ : ℝ) := 1024*(batch N w)*τ
def product (Q w : ℕ) (τ : ℝ) := 32*Q*w*τ

structure Frame (N Q w L : ℕ) (τ : ℝ) : Prop where
  scale : 0 < L
  small : L ≤ Q
  big : Q ≤ N
  col : 0 < w
  one : 1 ≤ τ

namespace Frame
variable (h : Frame N Q w L τ)
include h
theorem short : 0 < Q := h.scale.trans_le h.small
theorem wide : 0 < N := h.short.trans_le h.big
theorem len : L ≤ N := h.small.trans h.big
theorem batch_pos : 0 < batch N w := Nat.mul_pos h.wide h.col
theorem batch_le : N ≤ batch N w := Nat.le_mul_of_pos_right _ h.col
theorem drift_le : (L:ℝ) ≤ drift L τ := by
  unfold drift
  have e₀ := mul_le_mul_of_nonneg_left h.one (show (0:ℝ) ≤ 128*L by positivity)
  linarith
theorem recv : (batch N w:ℝ)+batch N w ≤ price N w τ := by
  unfold price
  have e₀ := mul_le_mul_of_nonneg_left h.one (show (0:ℝ) ≤ 1024*(batch N w) by positivity)
  linarith
theorem sides (β : Bool) : Q ≤ spanAt N Q β ∧ spanAt N Q β ≤ N := by
  unfold spanAt;cases β <;> simp [h.big]

theorem bill {D₀ : Batch.Dims} (x : Batch.rowTile D₀ = Q) (y : Batch.colTile D₀ = w)
    (β : Bool) (k : ℕ) :
    Batch.bill D₀ (spanAt N Q β) k (product Q w τ) ≤
      allowance N w τ + (k:ℝ)*(((spanAt N Q β/L+1:ℕ):ℝ)*drift L τ) := by
  let n := spanAt N Q β
  have a := h.sides β
  have s : (count n Q:ℝ)*Q ≤ 2*n := by
    exact_mod_cast (show count n Q * Q ≤ 2*n by
      rw [count,Nat.succ_mul];have g := Nat.div_mul_le_self n Q;unfold n at *;omega)
  have r : (count k w:ℝ)*w ≤ k+w := by
    exact_mod_cast (show count k w * w ≤ k+w by
      rw [count,Nat.succ_mul];exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _)
  have z : (n:ℝ) ≤ ((n/L+1:ℕ):ℝ)*L := by
    exact_mod_cast Root.Bands.cover n h.scale
  have b : (n:ℝ) ≤ N := Nat.cast_le.mpr a.2
  rw [Batch.bill,x,y]
  unfold product allowance batch drift
  rw [Nat.cast_mul]
  have a₀ := mul_le_mul s r (by positivity) (by positivity)
  have b₀ := mul_le_mul_of_nonneg_right a₀ (show 0 ≤ τ from zero_le_one.trans h.one)
  have e₀ := mul_le_mul_of_nonneg_right b (show 0 ≤ (w:ℝ)*τ from mul_nonneg (by positivity)
    (zero_le_one.trans h.one))
  have u₀ := mul_le_mul_of_nonneg_right z (show 0 ≤ (k:ℝ)*τ from mul_nonneg (by positivity)
    (zero_le_one.trans h.one))
  have : 0 ≤ τ := zero_le_one.trans h.one
  change (count n Q:ℝ)*_ ≤ _ + (k:ℝ) * (((n/L+1:ℕ):ℝ)*_)
  linarith only [b₀,e₀,u₀,show 0 ≤ (n:ℝ)*(k+w)*τ by positivity]
end Frame

end Expense
end Wire
end NR15.WP
