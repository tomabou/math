import NR53.DunlinPatchMarked
import NR53.WideLabLedgerOrigin

/-! Use the actual current coordinates of the reversed virtual pins, keeping their enumerated order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}

open Crop
variable [Fintype V] {c : Upper (Fin m)}
  {ρ : Fin m → Fin m} {π χ p₀ s₀ : Fin m → ℤ}
  {k j₀ : Fin m}

variable {E E' B₀ B₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {z : Ext F (Fin m → F)} {W Y₀ Y₁ : List (Fin m)}
  {M N : Form F (Fin m → F)} {φ : Fin m → Fin m} {w b₁ : ℤ}
  {Q : FamilyOut F (Fin m)}

theorem Change.preimage (y : Change e B D D' H Y) (d : Synced e B D c ρ π χ)
    (d' : ∀ g, B.legal g (D' g)) (n₀ : l.Nodup) (all : ∀ g, g ∈ l) :
    ∃ L : List (Fin m), L.map e = turns D D' l ∧ L.Nodup ∧
      ∀ i, i ∈ L ↔ i ∈ Y ∧ i ∈ c.hidden := by
  obtain ⟨Z,q⟩ := transfer_list e (turns D D' l) (by
    intro i h
    obtain ⟨a,_,_,rfl⟩ := (y.moved d d' all i).mp h
    exact ⟨a,rfl⟩)
  have m := turns_nodup d.valid d' n₀
  rw [← q] at m
  refine ⟨Z,q,m.of_map _,?_⟩
  intro i
  have s := y.moved d d' all (e i)
  rw [← q] at s
  simpa [e.injective.eq_iff,and_assoc] using s

end NR53.Wedge.Spin.Deferred.Ledger
