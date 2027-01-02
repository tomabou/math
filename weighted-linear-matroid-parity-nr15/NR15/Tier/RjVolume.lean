import NR15.Tier.RgRope
import NR15.Tier.SdMask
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


def cells (κ : Replace.Packet F) (a t : ℕ) := (range a).filter (fun i => places κ t i)

theorem compact_le (κ : Replace.Packet F) (a t : ℕ) :
    Compact.count (directory κ a t) ≤ #(cells κ a t) + 1 := by
  rw [directory,(Compact.built _ _).size]
  have b₀ : (range a).filter (fun i => cover κ a t i) ⊆ insert 0 (cells κ a t) := by
    intro i e
    obtain ⟨v₁,w⟩ := mem_filter.mp e
    have b := mem_range.mp v₁
    rw [cover,tab_in _ _ b,Bool.or_eq_true,decide_eq_true_eq] at w
    exact mem_insert.mpr (w.imp_right fun h => mem_filter.mpr ⟨v₁,h⟩)
  exact (card_le_card b₀).trans (card_insert_le _ _)

theorem Labels.totals (z : Labels n κ μ y) (q : ℕ) :
    ∑ t ∈ carriers κ y q, (selected κ y q t).1 ≤ κ.1 := by
  have d₀ : Set.PairwiseDisjoint (↑(carriers κ y q)) (pieces κ μ y q) :=
    fun _ _ _ _ e => piece_separate e
  rw [sum_congr rfl (g:=fun t => #(pieces κ μ y q t)) (fun _ _ => z.length_eq),
    ← card_biUnion d₀]
  refine (card_le_card ?_).trans_eq (card_range κ.1)
  intro i e
  obtain ⟨_,_,r⟩ := mem_biUnion.mp e
  exact mem_range.mpr (mem_piece.mp r).1

namespace Engine
variable (h : Engine n d N H Q κ μ m) (z : Labels n κ μ y)
include h z

theorem splits (r : a ≤ n) (q : ℕ) :
    Set.PairwiseDisjoint (↑(carriers κ y q)) (cells κ a) := by
  intro k b₀ l c₀ y
  have d₁ := h.apart z (mem_carrier.mp b₀).1 (mem_carrier.mp c₀).1
     (h.in_carrier z b₀) (h.in_carrier z c₀) y
  apply disjoint_left.mpr
  intro i e f
  have o : i < n := (mem_range.mp (mem_filter.mp e).1).trans_le r
  have w₀ : (⟨i,o⟩ : Fin n) ∈ Old.area n κ k := (mem_filter.mp e).2
  exact Set.disjoint_left.mp d₁ w₀ (mem_filter.mp f).2

theorem volume (r : a ≤ n) (q : ℕ) :
    ∑ t ∈ carriers κ y q, Compact.count (directory κ a t) ≤ a + κ.1 := by
  apply le_trans (sum_le_sum (fun t _ => compact_le κ a t))
  rw [sum_add_distrib,← card_biUnion (h.splits z r q),sum_const,nsmul_eq_mul,mul_one]
  refine Nat.add_le_add ((card_le_card ?_).trans_eq (card_range a))
    ((card_filter_le ..).trans_eq (card_range _))
  intro i e
  obtain ⟨_,_,p⟩ := mem_biUnion.mp e
  exact (mem_filter.mp p).1

end Engine
end NR15.Spur

