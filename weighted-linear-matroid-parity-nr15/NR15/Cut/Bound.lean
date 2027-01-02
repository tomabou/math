import NR15.Cut.Product

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cut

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

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook

open NR15.Filtered NR15.Radius NR15.Ruler NR15.Fathom
variable {file₀ : Refill.File F} {r₁ : ℕ} {sel₀ : Mem Bool}

variable {L : Ids}
local notation "φ" => Cut.gather n κ L

local notation "Λ" => orderTag n (Cut.gather n κ L)
local notation "Γ" => orderTag n κ


theorem allowance (a : Spin.Structure (Fin n)) (L : List (Fin n)) :
    Limited (Γ) a L (κ.1:ℤ) := by
  intro cut _
  have e (t : ℕ) : Height.tally (Γ) cut t ≤ 1 := by
    rw [Height.tally]
    exact (sub_le_self _ (by split <;> norm_num)).trans (meet_bound ..).2
  exact (sum_le_sum (s:=range (Γ).count) (fun t _ => e t)).trans_eq (by
    rw [sum_const,card_range,nsmul_eq_mul,mul_one];rfl)

namespace Choice
variable (e : Choice κ.1 f L) (h : Hull.Given n d N H Q κ D p₀ μ m)
include e

theorem depth (i : Fin n) :
    #((range (φ).1).filter (fun k => Reel.flagged (φ) (fun _ : Fin n => True) k ∧
      i ∈ Old.area n (φ) k)) ≤ Rudder.frequency κ f i := by
  apply card_le_card_of_injOn L.2
  · intro k w
    obtain ⟨t,_,r⟩ := mem_filter.mp w
    have b : k < L.1 := mem_range.mp t
    rw [area b] at r
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (e.bound b),e.selected b⟩,r⟩
  exact fun _ a _ b => e.inject (mem_range.mp (mem_filter.mp a).1) (mem_range.mp (mem_filter.mp b).1)
end Choice

end NR15.Cut
