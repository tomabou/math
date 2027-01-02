import NR15.Tier.RaEngine
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


def region (n : ℕ) (κ : Replace.Packet F) (k : ℕ) :=
  univ.filter fun i : Fin n => i ∈ Old.area n κ k

def size (n : ℕ) (κ : Replace.Packet F) (k : ℕ) := #(region n κ k)
def level (n : ℕ) (κ : Replace.Packet F) (k : ℕ) := Nat.log 2 (size n κ k)

theorem mem_region : i ∈ region n κ k ↔ i ∈ Old.area n κ k := by
  simp [region]

omit [NeZero n] in
theorem size_le : size n κ k ≤ n :=
  (card_filter_le ..).trans_eq (card_univ.trans (Fintype.card_fin _))

omit [NeZero n] in
theorem level_lt : level n κ k < logFactor n + 1 :=
  Nat.lt_succ_of_le (Nat.log_mono_right (size_le.trans (Nat.le_add_right _ _)))

theorem size_mono (a₀ : Old.area n κ k ⊆ Old.area n κ l) : size n κ k ≤ size n κ l :=
  card_le_card (fun _ e => mem_region.mpr (a₀ (mem_region.mp e)))

theorem level_mono (a₀ : Old.area n κ k ⊆ Old.area n κ l) : level n κ k ≤ level n κ l :=
  Nat.log_mono_right (size_mono a₀)

namespace Engine
variable (h : Engine n d N H Q κ μ m)
include h

theorem positive_size (b₀ : k < κ.1) : 0 < size n κ k :=
  card_pos.mpr ⟨_,mem_region.mpr (h.proper b₀).pivot⟩

theorem band_meets
    (e : k < l) (a : l < κ.1) (s : Old.area n κ k ⊆ Old.area n κ t)
    (u₀ : Old.area n κ l ⊆ Old.area n κ t)
    (f : level n κ k = level n κ t) (g : level n κ l = level n κ t) :
    Old.area n κ k ⊆ Old.area n κ l := by
  rcases h.ordered.monotone _ _ e a with w|w
  · exact w
  have x₀ : Disjoint (region n κ l) (region n κ k) :=
    disjoint_left.mpr fun _ r₁ r₂ => Set.disjoint_left.mp w (mem_region.mp r₁) (mem_region.mp r₂)
  have r : size n κ l + size n κ k ≤ size n κ t := by
    rw [size,size,← card_union_of_disjoint x₀]
    exact card_le_card (union_subset (fun _ a => mem_region.mpr (u₀ (mem_region.mp a)))
      (fun _ a => mem_region.mpr (s (mem_region.mp a))))
  have v₁ : 2 ^ level n κ k ≤ size n κ k :=
    Nat.pow_log_le_self _ (h.positive_size (e.trans a)).ne'
  have v₂ : 2 ^ level n κ l ≤ size n κ l :=
    Nat.pow_log_le_self _ (h.positive_size a).ne'
  have v₃ : size n κ t < 2^(level n κ t+1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  rw [f] at v₁
  rw [g] at v₂
  rw [pow_succ] at v₃
  omega

end Engine
end NR15.Spur

