import NR15.Flag.PassPatchSafe

/-! Complete preparation of a single row. -/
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


include run stop raw
theorem portion (b : k ≤ j₀) :
    Patches N n G u₁ φ t₀ (t₀+k) (add (c₀) m₀ row₀ Y k) := by
  induction k with
  | zero => intro i y m; omega
  | succ k ih =>
    intro i y m
    have l : t₀+k < t := by omega
    by_cases f : i = t₀+k
    · subst i
      exact produces (Y:=add (c₀) m₀ row₀ Y k) run raw l
    have v : i < t₀+k := by omega
    intro e j w
    have p : j < length (c₀) i := by
      rw [length,show mode (c₀)=u₁ from rfl,e]
      exact w
    have g := limit (t₀:=t₀) (j₀:=j₀) (u₁:=u₁) run (v.trans l)
    have q := ((Nat.add_lt_add_left p (atTime (c₀) i)).trans_le g).trans_le (address_mono v)
    have h := q.trans_le (Nat.le_add_right _ (2*N))
    exact (skip (c:=(c₀)) (m:=m₀) (r:=row₀) (Y:=add (c₀) m₀ row₀ Y k)
      (j:=t₀+k) (.inl h)).trans (ih (by omega) i y v e j w)

theorem complete :
    Patches N n G u₁ φ t₀ (t₀+j₀) (line (c₀) m₀ row₀ Y) :=
  portion run raw stop le_rfl

end Patch
end Pass
end Bottom
end NR15.Flag.Ordered
