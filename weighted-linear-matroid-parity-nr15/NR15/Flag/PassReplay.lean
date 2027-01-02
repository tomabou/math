import NR15.Flag.PassHistory

/-! Correctness of the paid replay primitive on one whole interval.
Rows are selected by their immutable public query identifiers. -/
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


def Admits (e : Fin L ≃ Fold.Bucket b₀ ℓ) (n : ℕ) (G : Archive F)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N)
    (u : Bool) (a : ℕ) (W : Script.Trial F) :=
  ∀ j < W.2.1.1, ∃ φ, Ready e n ξ γ ψ u φ a (W.2.2 (W.2.1.2 j)) ∧
    Patches N n G u φ a (a+W.1.1) (W.2.2 (W.2.1.2 j)) ∧ Erasing e φ (a+W.1.1)

variable {X : Script.Trial F}
    (b : t₀+X.1.1 ≤ t) (align : ∀ j < X.1.1, X.1.2 j = actions G u₁ (t₀+j))
    (p : Set.InjOn X.2.1.2 (range X.2.1.1))
    (a₀ : Admits e n G ξ γ ψ u₁ t₀ X)
    (start : Ready e n ξ γ ψ u₁ φ t₀ (X.2.2 (X.2.1.2 j₀)))
    (blank : Patches N n G u₁ φ t₀ (t₀+X.1.1) (X.2.2 (X.2.1.2 j₀)))
    (er : Erasing e φ (t₀+X.1.1))

include z₀ run b align a₀
theorem blends : Script.Blends X := by
  intro t l j m
  obtain ⟨φ,q,v,d⟩ := a₀ j m
  exact maps z₀ run b align q v d l

include p start blank er
theorem replay (j : j₀ < X.2.1.1) :
    Ready e n ξ γ ψ u₁ φ (t₀+X.1.1) (Script.run X (X.2.1.2 j₀)) := by
  have c := compact z₀ run b align
  rw [Script.correct (blends z₀ run b align a₀) (c.toPreserves.census p) j]
  exact (history z₀ run b align start blank er le_rfl).1

end Pass
end Bottom
end NR15.Flag.Ordered
