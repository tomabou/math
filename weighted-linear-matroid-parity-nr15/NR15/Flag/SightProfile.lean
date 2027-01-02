import NR15.Flag.SightModes

/-! The numerical panel determines both the suffix mask and
the complete physical permutation of every solved card. -/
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

include r sch
theorem index (i : Fin L) : rawPivot (M,ℓ) i.val = (hub r.sound (e₀ i).val).val := by
  change Fold.headAt (Fold.Panel.directory M).1 ((Fold.Panel.order M ℓ).2 i.val) = _
  rw [sch.slot,r.valid.dir]; rfl

theorem tape_axis (i : Fin L) : (tape (M,ℓ)).2 i.val = (hub r.sound (e₀ i).val).val :=
  (tab_in 0 (rawPivot (M,ℓ)) (show i.val < size (M,ℓ) from i.isLt.trans_eq sch.length.symm)).trans
    (index r sch _)

include light in
theorem secured (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
    (p : Running r.sound M e₀ y s n G ξ γ ψ L) : Secured r.sound (ℓ+1) ξ := by
  intro a h
  obtain ⟨d,θ,m,w⟩ := p.ready a (completed e₀ h)
  exact confine light m w (r.complete m.valid calendar grows)

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
