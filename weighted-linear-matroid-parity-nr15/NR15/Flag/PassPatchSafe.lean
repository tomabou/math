import NR15.Flag.PassPatchSpan

/-! No reserved value used by an earlier replay is overwritten by
preparation. Neither is any physical input, current or future. -/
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


include run stop
theorem keep {v : ℕ} (b : k ≤ j₀)
    (p : v < address N n t₀ ∨ ∃ l, address N n l ≤ v ∧ v < address N n l + N) :
    add (c₀) m₀ row₀ Y k v = Y v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : t₀+k < t := by omega
    apply Eq.trans _ (ih (by omega))
    apply skip (c:=(c₀)) (j:=t₀+k)
    rcases p with p|⟨l,w,y⟩
    · exact .inl ((p.trans_le (address_mono (Nat.le_add_right _ k))).trans_le (Nat.le_add_right _ _))
    rcases le_or_gt l (t₀+k) with l|l
    · exact .inl (y.trans_le (Nat.add_le_add (address_mono l) (by omega : N ≤ 2*N)))
    exact .inr ((limit run e).trans ((address_mono l).trans w))

theorem ready (v : Ready e n ξ γ ψ u₁ φ t₀ Y) :
    Ready e n ξ γ ψ u₁ φ t₀ (line (c₀) m₀ row₀ Y) := by
  refine ⟨?_,?_⟩
  · intro i m
    have p := v.future i m
    refine ⟨?_,?_⟩
    · intro j l u
      exact (keep run stop le_rfl (.inr ⟨i.val,Nat.le_add_right _ _,
        Nat.add_lt_add_left j.isLt _⟩)).trans (p.light j l u)
    intro q g b
    exact (keep run stop le_rfl (.inr ⟨i.val,Nat.le_add_right _ _,
      Nat.add_lt_add_left (hub b₀ q).isLt _⟩)).trans (p.hub q g b)
  intro i p q j m
  have h := (old_wire run m (p.trans_le (by omega))).trans_le (address_mono p)
  exact (keep run stop le_rfl (.inl h)).trans (v.past i p q j m)

end Patch
end Pass
end Bottom
end NR15.Flag.Ordered
