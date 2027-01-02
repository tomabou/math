import NR15.Cut.Packet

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


structure Choice (l : ℕ) (f : ℕ → Prop) (L : Ids) : Prop where
  bound : ∀ ⦃k⦄, k < L.1 → L.2 k < l
  selected : ∀ ⦃k⦄, k < L.1 → f (L.2 k)
  order : ∀ ⦃k j⦄, k < j → j < L.1 → L.2 k < L.2 j
  all : ∀ ⦃t⦄, t < l → f t → ∃ k < L.1, L.2 k = t

theorem choice (h : ∀ k < l, m k = true ↔ f k) : Choice l f (enumerate m l) := by
  have u := enumerate_spec m l
  exact ⟨fun _ b => (u.valid _ b).1,fun _ b => (h _ (u.valid _ b).1).mp (u.valid _ b).2,
    Rescan.Renew.Glue.ordered_ids m l,fun _ b v => u.all _ b ((h _ b).mpr v)⟩

namespace Choice
variable (e : Choice l f L)
include e

theorem inject (a : k < L.1) (b : t < L.1) (c : L.2 k = L.2 t) : k = t :=
  le_antisymm (le_of_not_gt (fun d => (e.order d a).ne c.symm))
    (le_of_not_gt (fun d => (e.order d b).ne c))

theorem count : L.1 = #(Rudder.chosenSet l f) := by
  rw [← card_range L.1]
  apply card_bij (fun k _ => L.2 k)
  · exact fun k u => mem_filter.mpr ⟨mem_range.mpr (e.bound (mem_range.mp u)),
      e.selected (mem_range.mp u)⟩
  · exact fun _ x _ y => e.inject (mem_range.mp x) (mem_range.mp y)
  intro t b
  obtain ⟨k,g,w⟩ := e.all (mem_range.mp (mem_filter.mp b).1) (mem_filter.mp b).2
  exact ⟨k,mem_range.mpr g,w⟩

theorem short : L.1 ≤ l := e.count.trans_le ((card_filter_le ..).trans_eq (card_range _))
end Choice


end NR15.Cut
