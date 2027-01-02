import NR15.Flag.SightTrayHit
import NR15.Flag.SightPrefill

/-! An initial replay on the recursively solved levels is
sufficient to launch the entire current level. -/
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


local notation "Φ" => shadows M ℓ N B H
variable (h : Matches x M ℓ u₁ B H N) (small : k < B.1)
    (mov : Moving r.sound ℓ ξ ψ) (sec : Secured r.sound ℓ ξ)

variable {V : Grid F}
local notation "a₂" => tray M ℓ u₁ N n B V
open NR15.Root

local notation "wiring" => (address N n i₀.val + i.val)

variable (eval : Evaluates x ψ u₁ B.1 (cut B (dim N (Level.count x) u₁)) V)
include r sch h mov sec eval

theorem initial (small : k < B.1) :
    Ready e₀ n ξ' γ' ψ u₁ ((Φ) k) 0 (prefill (a₂) k) := by
  refine ⟨fun j _ => ⟨?_,?_⟩,fun _ y => (Nat.not_lt_zero _ y).elim⟩
  · intro i a t
    rw [from_light r sch small a t,eval k small i t,earlier r h small mov sec t]
    exact arrival r sch h small mov sec a
  intro c a t
  rw [from_hub r sch small a]
  exact h.read_at small t _

theorem loaded :
    Wave.Loaded e₀ n ξ' γ' ψ u₁ B (Φ) 0 L (prefill (a₂)) :=
  fun _ g => ⟨h.physical g.1,h.path r sch g.1,initial r sch h mov sec eval g.1⟩

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
