import NR15.Cut.Edges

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
variable (e : Choice κ.1 (large p κ μ cap) L) (h : Hull.Given n d N H Q κ D p₀ μ m)
    (g₀ : Uniform κ cap)
include e h g₀

theorem sight : ∃ z, Spur.Window n (φ) z := by
  obtain ⟨α,π,θ,σ,T,E,Z,w,y,-⟩ := h.witness
  have v := Spur.window w y
  refine ⟨fun k => Height.localAt (Γ) θ (L.2 k),?_,?_⟩
  · intro k l r i x b
    have c : l < L.1 := by obtain ⟨_,_,_,c,-⟩ := r;exact c
    have a : k < L.1 := by obtain ⟨_,_,a,-⟩ := r; exact lt_trans (show k < l from a) c
    rw [header a] at b
    change i ∈ Old.area n (φ) k at x
    rw [area a] at x
    obtain ⟨z,u⟩ := v.forward _ _ (e.edge h g₀ r) i x b
    constructor
    · change i ∈ Old.area n (φ) l;rw [area c];exact z
    change _ = _ + ((φ).2.1.2 k).2.2.2.1
    rw [header a]
    exact u
  intro k b i c
  change k < L.1 at b
  rw [column b (e.bound b)] at c
  obtain ⟨r,s,t⟩ := v.hit _ (e.bound b) i c
  constructor
  · change i ∈ Old.area n (φ) k;rw [area b];exact r
  change ((φ).2.1.2 k).2.2.1 ≤ _ ∧ _ < ((φ).2.1.2 k).2.2.1 + 2*((φ).2.1.2 k).2.2.2.1
  rw [header b];exact ⟨s,t⟩

end Choice

end NR15.Cut
