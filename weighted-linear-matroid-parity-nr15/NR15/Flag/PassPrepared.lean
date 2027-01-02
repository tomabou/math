import NR15.Flag.PassPatchFits

/-! A full interval can be processed by one call to the
paid primitive, with the same allowance for every valid cut. -/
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

namespace Patch
variable {c : Scene F} {m₀ : Mask F} {row₀ k : ℕ}

variable (raw : Physical m₀ row₀ N φ)
    (stop : t₀ + j₀ ≤ t)
local notation "c₀" => scene N n t₀ j₀ u₁ G

variable {I : Ids} {V : Grid F}
local notation "req" => ((((c₀),m₀),I,V) : Request F)


def Prepared (e : Fin L ≃ Fold.Bucket b₀ ℓ) (n : ℕ)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N)
    (u : Bool) (a b : ℕ) (m : Mask F) (I : Ids) (V : Grid F) :=
  ∀ j < I.1, ∃ φ, (u = false → Physical m (I.2 j) N φ) ∧
    Ready e n ξ γ ψ u φ a (V (I.2 j)) ∧ Erasing e φ (a+b)

variable (good : Prepared e n ξ γ ψ u₁ t₀ j₀ m₀ I V)
    (p : Set.InjOn I.2 (range I.1))

include run stop good
theorem admits : Admits e n G ξ γ ψ u₁ t₀ (job (req)) := by
  intro j h
  obtain ⟨φ,w,v,l⟩ := good j h
  have y : (job (req)).2.2 ((job (req)).2.1.2 j) =
      line (c₀) m₀ (I.2 j) (V (I.2 j)) := moved (q:=(req)) h
  rw [y]
  exact ⟨φ,ready run stop v,(fun a b d f => complete run (w f) stop a b d f),l⟩

include z₀ p
theorem served (j : ℕ) (h : j < I.1)
    (w : u₁ = false → Physical m₀ (I.2 j) N φ) (v : Ready e n ξ γ ψ u₁ φ t₀ (V (I.2 j)))
    (l : Erasing e φ (t₀+j₀)) :
    Ready e n ξ γ ψ u₁ φ (t₀+j₀) (invoke (req) (I.2 j)) := by
  have y : (job (req)).2.2 ((job (req)).2.1.2 j) =
      line (c₀) m₀ (I.2 j) (V (I.2 j)) := moved (q:=(req)) h
  refine replay (X:=job (req)) z₀ run stop (fun _ z => interval (c:=(c₀)) z) p
    (admits run stop good) (j₀:=j) ?_ ?_ l h
  · rw [y]; exact ready run stop v
  rw [y]; exact fun a b d f => complete run (w f) stop a b d f

end Patch
end Pass
end Bottom
end NR15.Flag.Ordered

