import NR15.Cut.Choice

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


namespace Choice
variable (e : Choice κ.1 f L) (h : Hull.Given n d N H Q κ D p₀ μ m)
include e

theorem offset_eq (b : k < L.1) : Old.delta n (φ) k = Old.delta n κ (L.2 k) := by
  rw [Old.delta,Old.delta,pin b,column b (e.bound b)]

theorem row (b : k < L.1) : Reel.step n (φ) k = Reel.step n κ (L.2 k) := by
  rw [Reel.step,Reel.step,pin b,e.offset_eq b]

include h

theorem proper (b : k < L.1) : Proper n d (φ) k := by
  have w := h.proper (e.bound b)
  constructor
  · rw [header b,pin b]; exact w.addr
  · rw [area b,pin b]; exact w.pivot
  · rw [pin b,e.offset_eq b]; exact w.diag
  · rw [area b,e.offset_eq b]; exact w.inside
  · rw [pin b,e.offset_eq b]; exact w.color

theorem ordered : Orderly n (φ) := by
  constructor
  · intro k b
    rw [area b,e.row b]; exact h.ordered.localAt _ (e.bound b)
  · intro j k a b
    rw [area b,area (a.trans b)]
    exact h.ordered.monotone _ _ (e.order a b) (e.bound b)
  intro k b
  rw [e.row b]
  exact h.ordered.unit _ (e.bound b)

end Choice

end NR15.Cut
