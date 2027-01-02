import NR15.Flag.SightMoving

/-! Recovery of spatial support and color for the previously
committed physical columns. -/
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

def Confined (b₀ : Level.Sound N x) (a : Fold.Slot x) (C : BasisAt F N) :=
  C (hub b₀ a) = axis F (hub b₀ a) ∧
  ∀ i ∈ Body b₀ a, ∀ j, C i j ≠ 0 → j ∈ Body b₀ a ∧
    ∀ u, Needs x u i → Needs x u j

theorem same_axis (g : axis F i j ≠ 0) : j = i :=
  Classical.byContradiction fun h => g (Pi.single_eq_of_ne h _)

include light in
theorem confine (h : Manifest x y s (top a) (hub b₀ a) d u Z n v θ)
    (e : Describes (hub b₀ a) d θ u (ξ a) (γ a))
    (size : d.n+1 = #(Body b₀ a)) : Confined b₀ a (ξ a) := by
  constructor
  · have w := e.1 none
    rw [h.pos.pivot] at w
    exact w
  intro i y j g
  obtain ⟨_|l,rfl⟩ := exact_space (fun j => in_body.mpr (h.pos.inside j)) h.pos.inj size y
  · rw [e.1] at g
    have w := (same_axis (i:=hub b₀ a) g).trans h.pos.pivot.symm
    subst j
    exact ⟨y,fun _ p => p⟩
  rw [e.1] at g
  change d.column l j ≠ 0 at g
  have b := tone_inj ((light j).symm.trans ((h.valid.valid.hues _ j g).trans (h.pos.color l)))
  exact ⟨in_body.mpr (h.valid.zone _ _ g),fun _ w => w.imp_right fun z =>
    of_decide_eq_true (b.trans (decide_eq_true z))⟩

def Secured (b₀ : Level.Sound N x) (ℓ : ℕ) (ξ : Fold.Slot x → BasisAt F N) :=
  ∀ a, lev b₀ a < ℓ → Confined b₀ a (ξ a)

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
