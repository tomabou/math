import NR15.Flag.SightCurve
import NR15.Flag.SightPay

/-! Along a chain of overlapping slots the packed chronology
is the reverse of the stack order. In particular a fresh light
axis is never a pivot of any preceding slot. -/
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


theorem contained (u : i ∈ Body b₀ a₀) (v : i ∈ Body b₀ a₁)
    (h : top a₀ ≤ top a₁) : Body b₀ a₁ ⊆ Body b₀ a₀ :=
  fun _ w => in_body.mpr (within b₀ (in_body.mp u) (in_body.mp v) h (in_body.mp w))

theorem strict (u : i ∈ Body b₀ (e i₀).val) (v : i ∈ Body b₀ (e j₁).val) (m : i₀ ≠ j₁) :
    top (e i₀).val ≠ top (e j₁).val := by
  intro q
  exact m (e.injective (Subtype.ext (same_slot u v q.le (q.symm.trans_le (Fold.depth b₀ _)))))

include z₀
theorem backward (u : i ∈ Body b₀ (e i₀).val) (v : i ∈ Body b₀ (e j₁).val)
    (h : top (e j₁).val < top (e i₀).val) : i₀.val < j₁.val := by
  induction j₁ using WellFounded.induction (measure (fun j : Fin L => j.val)).wf with
  | h j ih =>
    obtain ⟨c,g,r⟩ := chain v u h ((e j).property.trans (e i₀).property.symm)
    obtain ⟨k,p,rfl⟩ := heavy_time z₀ g
    have l : top (e k).val ≤ top (e i₀).val := g.1.1.trans_le (core_hit v u h).1
    rcases eq_or_lt_of_le l with m|m
    · have y : k = i₀ := e.injective (Subtype.ext
        (same_slot (r u) u m.le (m.symm.trans_le (Fold.depth b₀ _))))
      omega
    have z := ih k (show k.val < j.val by omega) (r u) m
    omega

theorem ahead (u : i ∈ Body b₀ (e i₀).val) (v : i ∈ Body b₀ (e j₁).val)
    (h : i₀.val < j₁.val) : top (e j₁).val < top (e i₀).val := by
  have m : i₀ ≠ j₁ := fun t => h.ne (congrArg Fin.val t)
  exact lt_of_not_ge fun p => h.not_gt (backward z₀ v u (lt_of_le_of_ne p (strict u v m)))

theorem unseen (u : i ∈ Light b₀ (e i₀).val) (h : j₁.val < i₀.val) :
    i ∉ Body b₀ (e j₁).val := by
  intro v
  exact (ahead z₀ v (mem_filter.mp u).1 h).not_ge
    (light_last u v ((e i₀).property.trans (e j₁).property.symm))

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
