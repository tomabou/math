import NR15.Tier.ArCharge
import NR15.Tier.ArView
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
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
variable (z₀ : Layered κ D μ q L) (h : Given n d N H Q κ D p₀ μ m)
include z₀ h


theorem limited (v : ∀ i, μ i → i ∈ Z) (u : Limited (Γ) α Z (Q:ℤ)) :
    Limited (Λ) α Z (Q:ℤ) := by
  intro C _
  let X := across n κ L C
  have a : Extends n κ L C X := z₀.lifted h C
  have b : Chosen (Γ) X α Z := by
    intro t _ _ y
    obtain ⟨k,r,g⟩ := a.outside _ y
    obtain ⟨j,e,d⟩ := ((z₀.exact _ r _).mp (in_cell.mp g)).2.2.1
    exact ⟨j,v _ d,e⟩
  have p := u _ b
  have c : (range L.1).biUnion (cell L) ⊆ range (Γ).count := by
    intro t y
    obtain ⟨k,r,g⟩ := mem_biUnion.mp y
    exact mem_range.mpr ((in_cell.mp g).2.trans_lt (z₀.bound h (mem_range.mp r)))
  change (∑ k ∈ range L.1, Height.tally (Λ) C k) ≤ _
  refine le_trans (sum_le_sum (fun k u => z₀.paid_cell h a (mem_range.mp u))) ?_
  rw [← sum_biUnion (z₀.separate h),sum_subset c]
  · exact p
  intro t y w
  apply Height.idle
  by_contra e
  obtain ⟨k,v,d⟩ := a.outside t e
  exact w (mem_biUnion.mpr ⟨k,mem_range.mpr v,d⟩)

theorem engine : Engine n d N H Q (φ) μ m := by
  obtain ⟨α,π,P,σ,T,E,Z,p,c,_,v,l⟩ := h.witness
  refine ⟨⟨h.positive,h.rows,h.rank,z₀.le.trans h.tall,h.cols,z₀.le.trans h.count⟩,
    h.bits,z₀.room h,z₀.valid h,fun {_} b => z₀.proper h b,⟨_,z₀.watch h p c⟩,α,Z,v,?_⟩
  exact z₀.limited h v l

end Layered
end NR15.Hull

