import NR15.Flag.WavePort

/-! Only the rows targeting a specific interval travel through
that subproblem. Their intended functionals are fixed in advance. -/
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

namespace Wave
abbrev Forms (F : Type) [Field F] (N : ℕ) := ℕ → ℕ → Dual F (Fin N → F)


def Loaded (e : Fin L ≃ Bucket b₀ ℓ) (n : ℕ)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N)
    (u : Bool) (B : Bank F) (Φ : Forms F N) (a b : ℕ) (V : Grid F) :=
  ∀ j, ranges B a b j →
    (u = false → Patch.Physical B.2 j N (Φ j)) ∧ Erasing e (Φ j) (due B j) ∧
    Ready e n ξ γ ψ u (Φ j) a (V j)

variable {B : Bank F} {V : Grid F} {Φ : Forms F N}
    (l : Loaded e n ξ γ ψ u₁ B Φ t₀ j₀ V)

include l
theorem Loaded.left (p : k₀ ≤ j₀) : Loaded e n ξ γ ψ u₁ B Φ t₀ k₀ V :=
  fun j h => l j ⟨h.1,h.2.1,h.2.2.trans_le p⟩

include ext in
theorem Loaded.next (p : t₀ ≤ t) : Loaded e n ξ' γ' ψ u₁ B Φ t₀ j₀ V := by
  intro j h
  obtain ⟨w,k,g⟩ := l j h
  exact ⟨w,k,transfer ext g p⟩

theorem Loaded.incoming (k₀ : ℕ) :
    Patch.Prepared e n ξ γ ψ u₁ t₀ k₀ B.2 (ids B (t₀+k₀) j₀) V := by
  intro j v
  have w := selects v
  obtain ⟨y,g,h⟩ := l _ ⟨w.1,(Nat.le_add_right _ _).trans w.2.1,w.2.2⟩
  exact ⟨_,y,h,fun _ u => g _ (u.trans_le w.2.1)⟩

include z₀ run
theorem Loaded.advanced (m : t₀+k₀ ≤ t) :
    Loaded e n ξ γ ψ u₁ B Φ (t₀+k₀) j₀
      (result ((Patch.scene N n t₀ k₀ u₁ G,j₀),B,V)) := by
  intro j h
  obtain ⟨v,b,w⟩ := l _ ⟨h.1,(Nat.le_add_right _ _).trans h.2.1,h.2.2⟩
  obtain ⟨i,p,rfl⟩ := gives h
  exact ⟨v,b,Patch.served z₀ run m (l.incoming k₀) injective i p v w
    (fun i u => b i (u.trans_le h.2.1))⟩

end Wave
end Pass
end Bottom
end NR15.Flag.Ordered

