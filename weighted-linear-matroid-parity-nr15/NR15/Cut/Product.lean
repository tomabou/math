import NR15.Cut.Rules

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

include h in
theorem product :
    Shoal.charged (φ) (fun _ : Fin n => True) = productAt n κ f := by
  have t : Shoal.charged (φ) (fun _ : Fin n => True) =
      chain (Reel.step n (φ)) (Reel.flagged (φ) (fun _ : Fin n => True)) L.1 := by
    simp only [Shoal.charged,Reel.marked,Nat.zero_add]
    rfl
  rw [t]
  apply Filtered.reorder (R:=fun k j => k < L.1 ∧ L.2 k = j)
  · exact fun _ b _ => ⟨_,e.bound b,e.selected b,b,rfl⟩
  · intro j b r
    obtain ⟨k,q,w⟩ := e.all b r
    exact ⟨k,q,⟨_,(e.proper h q).pivot,trivial⟩,q,w⟩
  · exact fun k j r => r.2 ▸ e.row r.1
  · exact fun _ _ _ a b => a.2.symm.trans b.2
  · exact fun _ _ _ a b => e.inject a.1 b.1 (a.2.trans b.2.symm)
  rintro k _ i _ ⟨b,rfl⟩ ⟨_,rfl⟩ w l
  exact False.elim ((e.order w b).not_ge l.le)

end Choice

end NR15.Cut
