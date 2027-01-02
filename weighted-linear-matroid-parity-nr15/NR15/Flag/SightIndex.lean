import NR15.Flag.SightWrite

/-! Modes are persistent after the final visit of an axis. -/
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

namespace Sight
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable (p : Running r.sound M e₀ y s n G ξ γ ψ L)
include r sch p
local notation "B₁" => ((M,ℓ),G)

theorem unchanged (l : t₀ ≤ L)
    (h : ∀ j : Fin L, t₀ ≤ j.val → i ∉ Body r.sound (e₀ j).val) :
    modes (B₁) i.val = record (B₁) t₀ i.val := by
  have b : size (M,ℓ) = L := sch.length
  rw [modes]; change record (B₁) (size (M,ℓ)) i.val = _
  rw [b]
  suffices g : ∀ k, t₀ ≤ k → k ≤ L → record (B₁) k i.val = record (B₁) t₀ i.val from
    g _ l le_rfl
  intro k w v
  induction w with
  | refl => rfl
  | @step k u ih =>
    exact (write_free r sch p ⟨k,v⟩ (h _ u)).trans (ih (by omega))

theorem inactivity (h : ¬∃ j, i ∈ Body r.sound (e₀ j).val) :
    modes (B₁) i.val = 0 :=
  unchanged r sch p (Nat.zero_le _) (fun j _ v => h ⟨j,v⟩)

theorem activity (h : Latest e₀ i₀ i) :
    modes (B₁) i.val = if i = hub r.sound (e₀ i₀).val then 1 else γ (e₀ i₀).val i + 2 :=
  (unchanged r sch p i₀.isLt h.2).trans (write_hit r sch p _ h.1)

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
