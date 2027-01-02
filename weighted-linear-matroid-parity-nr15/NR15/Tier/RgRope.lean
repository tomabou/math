import NR15.Tier.RfBlocks
import NR15.Tier.RdLabels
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

variable {y : Schedule}

local notation "slots₀" => selected κ y q t


def carriers (κ : Replace.Packet F) (y : Schedule) (q : ℕ) :=
  (range κ.1).filter fun t => 0 < (selected κ y q t).1

def debt (n : ℕ) (κ : Replace.Packet F) (y : Schedule) (q t : ℕ) :=
  surcharge (orderTag n κ) (Height.slots (selected κ y q t).2 (selected κ y q t).1) (times κ y)

theorem mem_carrier : t ∈ carriers κ y q ↔ t < κ.1 ∧ 0 < (slots₀).1 := by
  simp [carriers]

namespace Engine
variable (h : Engine n d N H Q κ μ m) (z : Labels n κ μ y)
include h z

theorem in_carrier (w : t ∈ carriers κ y q) : Active κ μ y q t := by
  obtain ⟨a,u⟩ := mem_piece.mp (z.inside (mem_carrier.mp w).2)
  exact (h.active z a u).2

theorem stretched (u₀ : k + 1 < (slots₀).1) :
    Edge (Γ) ((slots₀).2 k) ((slots₀).2 (k+1)) := by
  have e := increasing (Nat.lt_succ_self k) u₀
  obtain ⟨v₁,p₁⟩ := mem_piece.mp (z.inside (Nat.lt_of_succ_lt u₀))
  obtain ⟨v₂,p₂⟩ := mem_piece.mp (z.inside u₀)
  have v := (h.proper v₁).pivot
  exact ⟨_,v,e,v₂,h.comparable z e v₂ p₁ p₂ v,
    fun _ a b w => z.vacant u₀ a b
      (mem_piece.mpr ⟨b.trans v₂,h.interior z (Nat.le_of_lt a) b.le v₂ p₁ p₂ v w⟩)⟩

theorem rope : Rope (Γ) (slots₀).2 (slots₀).1 (times κ y) :=
  ⟨fun _ w => (mem_piece.mp (z.inside w)).1,
    fun _ w => h.stretched z w,fun _ w => z.spacing w⟩

theorem connected (g : ∀ i : Fin n, μ i → i ∈ Z) :
    Height.Chain (Γ) Z (Height.slots (slots₀).2 (slots₀).1) (times κ y) := by
  apply (h.rope z).chain
  intro k v
  obtain ⟨i,w,f⟩ := (mem_piece.mp (z.inside v)).2.1.1
  exact ⟨i,g i f,w⟩

theorem within (a₀ : 0 < (slots₀).1) : (slots₀).1 ≤ H := by
  let i := Old.pin n κ ((slots₀).2 0)
  obtain ⟨v₁,p₁⟩ := mem_piece.mp (z.inside a₀)
  have v := (h.proper v₁).pivot
  rw [z.length_eq]
  apply le_trans _ (h.depth i)
  apply card_le_card
  intro j w
  obtain ⟨u,p⟩ := mem_piece.mp w
  refine mem_filter.mpr ⟨mem_range.mpr u,p.1.1,?_⟩
  obtain ⟨j,r,rfl⟩ := z.covers w
  rcases Nat.eq_zero_or_pos j with rfl|j₁
  · exact v
  exact h.comparable z (increasing j₁ r) u p₁ p v

end Engine

theorem piece_separate
    (u : k ≠ l) : Disjoint (pieces κ μ y q k) (pieces κ μ y q l) := by
  exact disjoint_left.mpr fun _ a b =>
    u ((mem_piece.mp a).2.2.symm.trans (mem_piece.mp b).2.2)

theorem Engine.surcharges (h : Engine n d N H Q κ μ m) (z : Labels n κ μ y) (q : ℕ) :
    ∑ t ∈ carriers κ y q, debt n κ y q t ≤ Q := by
  obtain ⟨α,Z,p,l⟩ := h.cap
  have w := sum_surcharge (C:=carriers κ y q) l
    (pieces:=fun t => Height.slots (selected κ y q t).2 (selected κ y q t).1)
    (times:=fun _ => times κ y) (by
      intro i _ j _ h
      dsimp only [Function.onFun]
      rw [z.section_eq,z.section_eq]
      exact piece_separate h) (fun _ _ => h.connected z p)
  exact Nat.cast_le (α:=ℤ) |>.mp w

end NR15.Spur

