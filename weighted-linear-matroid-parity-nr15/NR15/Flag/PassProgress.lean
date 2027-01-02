import NR15.Flag.PassKeep

/-! Extend the level by the single next timestamp. Numeric tables
are updated only at the new addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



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


variable (p₀ : Running b₀ M e y s n G ξ γ ψ i₀.val)
    (v₀ : Solved b₀ (e i₀).val y s (address N n i₀.val) G.1.1 G.1.2 ξ γ ψ o₁ d P₀ θ)
    {f₁ : BasisAt F N} {h₁ : TagAt N}
    (u₀ : Describes (hub b₀ (e i₀).val) d θ o₁.1.1 f₁ h₁)
local notation "e₁" => (Subtype.val (e i₀))
local notation "r₁" => push G (Fin.val (e₁)) (Fin.val i₀) o₁
local notation "v₁" => write ξ (e₁) f₁
local notation "w₁" => write γ (e₁) h₁


include v₀ u₀

theorem print_now :
    Printed x y s (top (e₁)) (hub b₀ (e₁)) ((r₁).1.1 (e₁).val) (r₁).1.2
      (address N n (i₀.val+1)) (limit b₀ (e₁)) ((v₁) (e₁)) ((w₁) (e₁)) := by
  rw [address_step]
  simp only [push,store_same,write,ite_true]
  exact ⟨d,θ,v₀.frame,u₀⟩

include z₀
theorem logged_now :
    logged b₀ (e₁) y s (address N n i₀.val) (r₁).1.1 (v₁) (w₁) ψ ((r₁).2 i₀.val) := by
  have g : Extends e i₀.val G ξ γ (r₁) (v₁) (w₁) := written rfl
  have q : Solved b₀ (e₁) y s (address N n i₀.val) (r₁).1.1 G.1.2 (v₁) (w₁) ψ o₁ d P₀ θ :=
    persist (fun _ h => g.prior _ (earlier_child z₀ h.1)) v₀
  have y : (r₁).2 i₀.val = o₁ := store_same _ _ _
  rw [y]
  refine ⟨store_same _ _ _,_,_,_,_,q,?_⟩
  simp only [write,ite_true]
  exact u₀

include p₀
theorem progress :
    Running b₀ M e y s n (r₁) (v₁) (w₁) ψ (i₀.val+1) := by
  have g : Extends e i₀.val G ξ γ (r₁) (v₁) (w₁) := written rfl
  have y : m ≤ address N n i₀.val :=
    ((le_max_right _ _).trans p₀.room).trans (Nat.le_add_right _ _)
  refine ⟨i₀.isLt,p₀.room,p₀.leaves.grow v₀.grows y,?_,still_front p₀ g,?_⟩
  · intro a h
    rcases next_slot h with rfl|h
    · exact print_now v₀ u₀
    exact still_printed p₀ g h (by omega) v₀.grows
  intro i h
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with t|m
  · rw [show i = i₀ from Fin.ext t]
    exact logged_now z₀ v₀ u₀
  exact still_past z₀ p₀ g m

end Pass
end Bottom
end NR15.Flag.Ordered
