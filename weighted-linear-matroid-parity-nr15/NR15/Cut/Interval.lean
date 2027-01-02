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


def large (p : Mouth.Scale) (κ : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ) :=
  keep p κ μ cap false true

theorem large_iff :
    large p κ μ cap k ↔ outside κ μ cap k ∧ p.2.2 < Mouth.mass p (Old.area n κ k) := by
  simp [large,keep]

theorem interval (h : Hull.Given n d N H Q κ D p₀ μ m) (g : Uniform κ cap)
    (a : k < t) (b : t < l) (c : l < κ.1)
    (e : large p κ μ cap k) (v : large p κ μ cap l)
    (u : i ∈ Old.area n κ k) (w : i ∈ Old.area n κ l) (r : i ∈ Old.area n κ t) :
    large p κ μ cap t := by
  have x := h.nested a.le (b.trans c) u r
  have y := h.nested b.le c r w
  rw [large_iff] at e v ⊢
  refine ⟨⟨fun z => e.1.1 (g (a.trans (b.trans c)) i u
    ((Nat.add_le_add_right (mono _ _ a.le) _).trans (z.2 i r))),?_⟩,
    e.2.trans_le (Mouth.monotone x)⟩
  rintro ⟨j,s,t⟩
  exact v.1.2 ⟨j,y s,t⟩


end NR15.Cut
