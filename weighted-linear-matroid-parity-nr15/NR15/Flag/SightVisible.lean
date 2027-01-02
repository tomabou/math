import NR15.Flag.SightCover

/-! A previously computed column supported on a fresh light
axis uses only other axes in the same light slice. -/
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

variable (mov : Moving b₀ ℓ ξ ψ) (sec : Secured b₀ ℓ ξ)
include mov sec

theorem Moving.together (g : ψ i j ≠ 0) :
    (∀ u, Needs x u i → Needs x u j) ∧
    ∀ a, lev b₀ a = ℓ → (i ∈ Body b₀ a ↔ j ∈ Body b₀ a) := by
  by_cases h : ∃ a, lev b₀ a < ℓ ∧ i ∈ Body b₀ a
  · obtain ⟨b,l,y,t⟩ := mov.pick h
    rw [t] at g
    obtain ⟨v,w⟩ := (sec _ l).2 _ y j g
    exact ⟨w,fun a p => ⟨fun m => contained m y (lower (l.trans_eq p.symm) m y).le v,
      fun m => contained m v (lower (l.trans_eq p.symm) m v).le y⟩⟩
  rw [mov.idle _ h] at g
  have b := same_axis g
  subst j
  exact ⟨fun _ w => w,fun _ _ => Iff.rfl⟩

theorem Moving.fresh (f : lev b₀ a = ℓ) (h : i ∈ Light b₀ a) (g : ψ i j ≠ 0) :
    j ∈ Light b₀ a := by
  obtain ⟨t,v⟩ := mem_filter.mp h
  have u := (mov.together sec g).2
  exact mem_filter.mpr ⟨(u _ f).mp t,fun b y w => v b y ((u _ (y.2.symm.trans f)).mpr w)⟩

theorem Moving.outside (h : ¬∃ i₀, i ∈ Body b₀ (e i₀).val) (g : ψ i j ≠ 0)
    (i₀ : Fin L) : j ∉ Body b₀ (e i₀).val :=
  fun m => h ⟨i₀,((mov.together sec g).2 _ (e i₀).property).mpr m⟩

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
