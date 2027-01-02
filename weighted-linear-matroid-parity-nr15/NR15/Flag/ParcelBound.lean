import NR15.Flag.ParcelBuild
import NR15.Flag.ParcelOwner

/-! Cardinality bounds of all enumerations used during the
directory pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {s : Fin N → ℤ} {m : ℕ}
open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {i j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)}



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom

open NR15.Tier.Fold
namespace Pass
variable {L ℓ t₀ j₀ k₀ : ℕ} {e : Fin L ≃ Fold.Bucket b₀ ℓ}
    {i₀ j₁ : Fin L}
    {ξ ξ' : Fold.Slot x → BasisAt F N} {γ γ' : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N} {P₀ : Bundle.Packet} {o₁ : Outlet F} {W : Mem Card}

variable {G G' : Archive F}
    (z₀ : Schedule b₀ M ℓ e)
    (run : Running b₀ M e y s n G ξ γ ψ t)
    (ext : Extends e t G ξ γ G' ξ' γ')


variable {u₁ : Bool}
open Bundle

variable {u₂ : Bool} {φ : ℕ → Dual F (Fin N → F)}
    {Y Y' : Mem F}

namespace Parcel
open Sight Echo
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable {H V : Grid F} {P : Echo.Book F}
local notation "S₀" => ((M,ℓ) : Site F)
local notation "R₀" => (((S₀),N) : Root F)
local notation "P₀₀" => build (R₀)

theorem narrow {I : Ids} {S : Finset (Fin N)} (h : Names I S) : I.1 ≤ N := by
  rw [h.2,Finset.card_image_of_injective _ Fin.val_injective]
  simpa using card_le_univ S

include r sch in
theorem bounded : Bounded (R₀) (Level.count x) := by
  have l : size (S₀) = L := sch.length
  refine ⟨l.trans_le (length_cap e₀),?_⟩
  intro j h
  let k : Fin L := ⟨j,h.trans_eq l⟩
  have b : (Fold.fringe (lists (S₀) k.val)).1 ≤ N := by
    rw [lists,at_slot r sch k]
    exact narrow (r.more _).fringe
  have g : #(Light r.sound (e₀ k).val) ≤ N := by simpa using card_le_univ (Light r.sound (e₀ k).val)
  exact ⟨b,narrow (lights r sch k),Nat.mul_le_mul_left 3 ((small r sch k).trans g)⟩

end Parcel
end Pass
end Bottom
end NR15.Flag.Ordered
