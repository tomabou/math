import NR15.Flag.PassStep

/-! The input hypotheses of the executable replay are exactly
the per-probe readiness conditions. No assumptions are imposed
on rows outside the active inquiry list. -/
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


variable {B : Script.Track F} {W₁ : Script.Trial F}
    (b : t₀+B.1 ≤ t) (align : ∀ j < B.1, B.2 j = actions G u₁ (t₀+j))
    (start : Ready e n ξ γ ψ u₁ φ t₀ Y)
    (blank : Patches N n G u₁ φ t₀ (t₀+B.1) Y)
    (er : Erasing e φ (t₀+B.1))

include z₀ run b align start blank er

theorem history (jk : j₀ ≤ B.1) :
    Ready e n ξ γ ψ u₁ φ (t₀+j₀) (Script.history B Y j₀) ∧
    Patches N n G u₁ φ (t₀+j₀) (t₀+B.1) (Script.history B Y j₀) := by
  induction j₀ with
  | zero => exact ⟨start,blank⟩
  | succ j ih =>
    obtain ⟨s,m⟩ := ih (Nat.le_of_succ_le jk)
    have y : Script.history B Y (j+1) = Script.change (actions G u₁ (t₀+j))
        (Script.history B Y j) := by rw [← align j jk]; rfl
    rw [y,Nat.add_succ]
    have l := Nat.add_lt_add_left (show j < B.1 from jk) t₀
    exact ⟨(forward z₀ run s m er b l).2,after_patches run m b l⟩

theorem maps (jk : j₀ < B.1) :
    Script.Maps (B.2 j₀) (Script.history B Y j₀) (Script.history B Y (j₀+1)) := by
  obtain ⟨s,m⟩ := history z₀ run b align start blank er jk.le
  have y : Script.history B Y (j₀+1) = Script.change (B.2 j₀)
      (Script.history B Y j₀) := rfl
  rw [y,align j₀ jk]
  exact (forward z₀ run s m er b (Nat.add_lt_add_left jk t₀)).1

end Pass
end Bottom
end NR15.Flag.Ordered
