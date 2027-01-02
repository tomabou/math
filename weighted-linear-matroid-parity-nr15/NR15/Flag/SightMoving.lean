import NR15.Flag.SightLatest

/-! A physical probe can be applied recursively by replacing
each axis by its highest already completed arm. -/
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

structure Moving (b₀ : Level.Sound N x) (ℓ : ℕ) (ξ : Fold.Slot x → BasisAt F N)
    (ψ : BasisAt F N) : Prop where
  idle : ∀ i, (¬∃ a, lev b₀ a < ℓ ∧ i ∈ Body b₀ a) → ψ i = axis F i
  atTop : ∀ i a, lev b₀ a < ℓ → i ∈ Body b₀ a →
    (∀ b, lev b₀ b < ℓ → i ∈ Body b₀ b → top a ≤ top b) → ψ i = ξ a i

theorem lower (h : lev b₀ a₁ < lev b₀ a₀) (u : i ∈ Body b₀ a₀)
    (v : i ∈ Body b₀ a₁) : top a₀ < top a₁ :=
  lt_of_not_ge fun y => h.not_ge (Nat.log_mono_right (card_le_card (contained v u y)))

variable (mov : Moving b₀ ℓ ξ ψ)
include mov
theorem Moving.pick (h : ∃ a, lev b₀ a < ℓ ∧ i ∈ Body b₀ a) :
    ∃ a, lev b₀ a < ℓ ∧ i ∈ Body b₀ a ∧ ψ i = ξ a i := by
  let V := univ.filter (fun a => lev b₀ a < ℓ ∧ i ∈ Body b₀ a)
  have m : V.Nonempty := by
    obtain ⟨a,g⟩ := h
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  obtain ⟨a,w,g⟩ := exists_min_image V Fold.top m
  obtain ⟨l,v⟩ := (mem_filter.mp w).2
  exact ⟨a,l,v,mov.atTop i a l v (fun b p q => g b (mem_filter.mpr ⟨mem_univ _,p,q⟩))⟩

theorem Moving.front (w : lev b₀ a = ℓ) : Frontier b₀ a ξ ψ := by
  constructor
  · intro c hc g i h
    have l : lev b₀ c < ℓ := lt_of_le_of_ne
      ((Nat.log_mono_right (card_le_card hc.sub)).trans_eq w)
      (fun k => g ⟨hc,w.trans k.symm⟩)
    refine mov.atTop i c l h (fun b p q => ?_)
    rw [hc.1]
    exact (core_hit (hc.sub h) q (lower (p.trans_eq w.symm) (hc.sub h) q)).1
  intro i h y
  refine mov.idle _ ?_
  rintro ⟨a',l,v⟩
  have u := shrink b₀ a h
  have k := (core_hit u v (lower (l.trans_eq w.symm) u v)).1
  have hv := in_body.mp v
  obtain ⟨j,r⟩ := (Level.layers b₀.own b₀.order (bot a+1)).covers i (k.trans_le hv.1)
  have left := lift_wide (wide le_rfl (Fold.depth b₀ a')) (in_body.mp (home b₀ a'))
    (within b₀ r hv k) j
  obtain ⟨c,b,v',_⟩ := child_exists h r left
  exact y ⟨c,b,v'⟩

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
