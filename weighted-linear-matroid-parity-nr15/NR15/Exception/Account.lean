import NR15.Exception.Each
import NR15.Tier.MePaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ

local notation "ars" => axisId a w v
local notation "ts" => timesId a κ w v
local notation "src" => point κ
local notation "val₀" => group κ w

variable {n₀ d₀ N₀ H₀ Q₀ b₀ a₀ l₀ k₀ t₀ v₀ : ι → ℕ}
  {f : ι → Replace.Packet F} {m₀ : ι → Mem Bool} {w₀ : ι → Mem ℕ}
  {X₀ Y₀ : ι → Grid F} {R₀ D₀ : ι → Directory}
  {Z₀ : Type} {z₀ : ι → Z₀}


theorem charged_le (h : 0 < H) (d₁ : 0 ≤ δ) :
    ((N*(H*H):ℕ):ℝ) + Spur.adjust δ H (N*(H*Q)) ≤ Spur.price δ N H Q := by
  have e : N*(H*H)+N*(H*Q) ≤ Spur.amount N H Q := by
    rw [← Nat.mul_add]
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
  apply le_trans (add_le_add_left (Spur.grow d₁ h (N*(H*H))) _)
  have y := Spur.adjust_mono e δ H
  unfold Spur.price Spur.adjust at *
  rwa [Nat.cast_add,mul_add] at y

theorem clearance (h : 0 < H) (d₁ : 0 ≤ δ) :
    ((N*(H*H):ℕ):ℝ) ≤ Spur.price δ N H Q := by
  have e : 0 ≤ Spur.adjust δ H (N*(H*Q)) := by unfold Spur.adjust; positivity
  exact (le_add_of_nonneg_right e).trans (charged_le h d₁)

theorem spent (p : Profile n d N H b Q κ m w Z g) (d₁ : 0 ≤ δ) :
    ∑ t ∈ range κ.1, charge δ N H b n κ m w t ≤ Spur.price δ N H Q := by
  unfold charge
  rw [sum_add_distrib,← sum_filter,sum_const,card_range,nsmul_eq_mul]
  have u : (κ.1:ℝ)*N ≤ ((N*(H*H):ℕ):ℝ) := by
    rw [mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left N p.length)
  exact (add_le_add u (effort p δ)).trans (charged_le (p.pos.trans_le p.limit) d₁)

theorem area (p : Profile n d N H b Q κ m w Z g) (d₁ : 0 ≤ δ) :
    Transmit.Area n d (Spur.price δ N H Q) := by
  have h := p.pos.trans_le p.limit
  have e := clearance (N:=N) (Q:=Q) h d₁
  have f := Nat.mul_pos h h
  refine ⟨le_trans ?_ e,le_trans ?_ e,le_trans ?_ e⟩
  · exact Nat.cast_le.mpr (p.width.trans (Nat.le_mul_of_pos_right _ f))
  · exact Nat.cast_le.mpr (p.rows.trans (p.width.trans (Nat.le_mul_of_pos_right _ f)))
  exact_mod_cast Nat.mul_le_mul p.width p.height


end NR15.Exception.Crew
