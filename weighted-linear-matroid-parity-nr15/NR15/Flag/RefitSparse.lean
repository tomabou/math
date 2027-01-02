import NR15.Flag.RefitQuiet
import NR15.Flag.RefitRise
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}

open Actual.Gauge Spin.Deferred.Nested
variable {ρ ψ : Fin n → Fin n} {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {m : Menu n}
  {J K G : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR15.Filtered NR15.Cedar Branched.Rescan
variable {x : Tableau F}

variable {Q P₂ : FamilyOut F (Fin n)} {ζ : Upper (Fin n)}
 {A₁ A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
 {K₀ K₁ : Form F (Fin n → F)} {names : Mem ℕ} {virtual : Mem Bool} {V : Grid F} {M : ℕ}



open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {N H a s₀ t₀ : ℕ}

theorem at_depth (u : Match.Straight n χ κ)
    (v : Slice.Depth n κ (Weave.marked N H b χ κ) t₀)
    (c : k < κ.1) (g : i ∈ Old.area n κ k) (h : t₀ ≤ aboveSlot κ i k) :
    mass (Slice.sort N H (b+1)) χ (Old.area n κ k) ≤ N*(b+1) := by
  by_contra! w
  have a : Glass.depth κ i.val κ.1 ≤ Glass.depth κ i.val k + t₀ := by
    apply le_trans _ (Nat.add_le_add_left (v i) _)
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro l m
    obtain ⟨j,t⟩ := mem_filter.mp m
    have z := mem_range.mp j
    by_cases e : l < k
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr e,t⟩)
    apply mem_union_right
    have p : Old.area n κ k ⊆ Old.area n κ l := by
      rcases (le_of_not_gt e).eq_or_lt with rfl|y
      · exact subset_rfl
      exact (u.ordered.monotone _ _ y z).resolve_right (fun x => Set.disjoint_left.mp x t g)
    refine mem_filter.mpr ⟨j,Weave.larger (w.trans_le ?_) _,t⟩
    apply sum_le_sum
    intro q _
    by_cases x : q ∈ Old.area n κ k
    · rw [ite_eq_left x,ite_eq_left (p x)]
    rw [ite_eq_right x]
    exact Nat.zero_le _
  have d := Glass.depth_lt (show Glass.has κ i.val k = true from g) c
  unfold aboveSlot mountSlot at h
  omega

def EarlierSmall (n N H b : ℕ) (κ : Replace.Packet F) (χ : Fin n → Bool)
    (ν : Fin n → Prop) :=
  ∀ k < κ.1, Pine.Calm ν (Old.area n κ k) →
    mass (Slice.sort N H (b+1)) χ (Old.area n κ k) ≤ N*(b+1) →
      Pine.Earlier n κ (Old.area n κ k) κ.1

theorem EarlierSmall.below (e : EarlierSmall n N H b κ χ ν) (u : Match.Straight n χ κ)
    (v : Slice.Depth n κ (Weave.marked N H b χ κ) t₀) (h : t₀ ≤ s₀) :
    EarlierBelow n κ ν s₀ :=
  fun _ a w _ g r => e _ a w (at_depth u v a g (h.trans r))

end Prefixes
end NR53.Repair.Actual.Middle.Veil
