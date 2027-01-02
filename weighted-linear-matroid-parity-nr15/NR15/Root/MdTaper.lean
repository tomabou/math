import NR15.Root.MdCheap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Scale
open NR15.Spur NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H M Q W : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ M₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}




variable [NeZero n] {y₀ : Schedule} {q : ℕ}
namespace Engine
variable (h : Spur.Engine n d N H Q κ μ m) (z : Labels n κ μ y₀)
include h z

theorem low (u : ∀ i : Fin n,
    #((range κ.1).filter fun k => Reel.flagged κ μ k ∧ i ∈ Old.area n κ k) ≤ M)
    (a₀ : 0 < ((selected κ y₀ q t)).1) : ((selected κ y₀ q t)).1 ≤ M := by
  let i := Old.pin n κ (((selected κ y₀ q t)).2 0)
  obtain ⟨v₁,p₁⟩ := mem_piece.mp (z.inside a₀)
  have v := (h.proper v₁).pivot
  rw [z.length_eq]
  apply le_trans _ (u i)
  apply card_le_card
  intro j w
  obtain ⟨u,p⟩ := mem_piece.mp w
  refine mem_filter.mpr ⟨mem_range.mpr u,p.1.1,?_⟩
  obtain ⟨j,r,rfl⟩ := z.covers w
  rcases Nat.eq_zero_or_pos j with rfl|j₁
  · exact v
  exact h.comparable z (increasing j₁ r) u p₁ p v


end Engine

theorem shortPlan (e : Spur.Engine n d N H W κ μ m)
    (h : M*W ≤ H*Q) (p : 0 < M) (q : M ≤ H)
    (r : ∀ i : Fin n,
      #((range κ.1).filter fun k => Reel.flagged κ μ k ∧ i ∈ Old.area n κ k) ≤ M) : Plan n d N H M Q κ μ m := by
  exact ⟨q,⟨W,h,e⟩,fun _ _ k => ⟨p,q,Engine.low e e.labels r k⟩,
    fun _ _ k => ⟨p,q,Engine.low e e.labels r k⟩⟩

end NR15.Root.Scale

namespace NR15.Root.Allowance
open NR15.Hull NR15.Hull.Layered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H M W Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P

variable {L : Layers}
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


namespace Layered
variable (z₀ : Layered κ D μ q L) (h : NR15.Hull.Given n d N H Q κ D p₀ μ m)
include z₀ h

theorem low (v : HeightBound κ D μ M) : ∀ i, #((range L.1).filter fun k => Reel.flagged (φ) μ k ∧ i ∈ place k) ≤ M := by
  intro i
  refine le_trans ?_ (v i)
  apply card_le_card_of_injOn (block L)
  · intro k w
    obtain ⟨e,_,y⟩ := mem_filter.mp w
    have k₀ := mem_range.mp e
    have a := z₀.source _ k₀
    obtain ⟨j,s,b⟩ := (z₀.last k₀).2.2.1
    have x := z₀.last k₀
    have t := h.inclusion a x.1 (show hi₀ k ≤ fin (src k) by
      exact Nat.le_sub_one_of_lt x.2.1) (h.blocks.next a).le
    rw [mask k₀] at y
    exact mem_filter.mpr ⟨mem_range.mpr a,⟨j,t s,b⟩,t y⟩
  intro k w l v e
  have p := mem_range.mp (mem_filter.mp w).1
  have r := mem_range.mp (mem_filter.mp v).1
  rcases lt_trichotomy k l with a|a|a
  · exact ((z₀.strict _ _ a r).ne e).elim
  · exact a
  exact ((z₀.strict _ _ a p).ne e.symm).elim


theorem track (p : 0 < M) (g : M ≤ H) (d₁ : HeightBound κ D μ M)
    (l : M*Q ≤ H*W) :
    Scale.Plan n d N H M W (φ) μ m := by
  exact Scale.shortPlan (z₀.engine h) l p g (low z₀ h d₁)

end Layered
end NR15.Root.Allowance
