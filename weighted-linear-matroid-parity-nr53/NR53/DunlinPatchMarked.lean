import NR53.DunlinChainMoves

/-! The accumulated pin word selects precisely the virtual part of the current pivot mask. -/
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

theorem Change.moved (d : Synced e B D c ρ π χ) (t : Change e B D D' H Y)
    (d' : ∀ g, B.legal g (D' g)) (all : ∀ g, g ∈ l) (i : Fin n) :
    i ∈ turns D D' l ↔ ∃ a ∈ Y, a ∈ c.hidden ∧ e a = i := by
  constructor
  · intro h
    obtain ⟨g,_,q⟩ := occurs h
    have u := in_turn d.valid d' q
    obtain ⟨_,_,y,z⟩ := d.hit g
    obtain ⟨a,rfl⟩ := z.reach u
    exact ⟨a,(t.mask _ _ u).mpr q,y.below ((z.zone _).mp u),rfl⟩
  rintro ⟨a,q,b,rfl⟩
  obtain ⟨g,u⟩ := d.all _ b
  exact turn_entry (all g) ((t.mask _ _ u).mp q)

end NR53.Wedge.Spin.Deferred.Ledger
