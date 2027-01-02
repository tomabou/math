import NR15.Flag.SightCombine

/-! The dark-only pass never reads a pale physical coordinate.
Its stored grid is therefore required to agree with the input
forms only on dark axes. -/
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

variable {B : Wave.Bank F} {H : Grid F} {k : ℕ}

structure Matches (x : Cabinet F) (M : Fold.Panel F) (ℓ : ℕ) (u : Bool)
    (B : Wave.Bank F) (H : Grid F) (N : ℕ) : Prop where
  mask : B.2.1 = table (M,ℓ)
  due : ∀ j < B.1, Wave.due B j ≤ size (M,ℓ)
  agrees : ∀ j < B.1, ∀ i : Fin N, Needs x u i → B.2.2.2 j i.val = H j i.val

def shadows (M : Fold.Panel F) (ℓ N : ℕ) (B : Wave.Bank F) (H : Grid F) : Wave.Forms F N :=
  fun j => curve (tape (M,ℓ)) (Wave.due B j) (H j) N
local notation "Φ" => shadows M ℓ N B H

variable (h : Matches x M ℓ u₁ B H N) (small : k < B.1)
include h small

theorem Matches.read_at (b : Needs x u₁ i) (t : ℕ) :
    Patch.peek B.2 k t i.val = (Φ) k t (axis F i) := by
  rw [shadows,curve,Probe.axisAt,read,Patch.peek,h.mask,h.agrees k small _ b]
  rfl

theorem Matches.physical (b : u₁ = false) :
    Patch.Physical B.2 k N ((Φ) k) :=
  fun _ _ => h.read_at small (.inl b) _

theorem Matches.done :
    (Φ) k (Wave.due B k) = Probe.row N (H k) :=
  reached (z:=tape (M,ℓ)) (C:=H k) (h.due k small) (Probe.row N (H k)) (fun _ => (Probe.axisAt _).symm)

include r sch in
theorem Matches.path : Erasing e₀ ((Φ) k) (Wave.due B k) :=
  fun _ p => erase_step p (h.due _ small) (tape_axis r sch _)

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
