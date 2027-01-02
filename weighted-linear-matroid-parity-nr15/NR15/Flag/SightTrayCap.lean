import NR15.Flag.SightTray

/-! Total row cost of a freshly seeded bank. -/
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
include r sch

theorem listed (i₀ : Fin L) :
    Names (fresh (M,ℓ) u₁ i₀.val) (shade x (Light r.sound (e₀ i₀).val) u₁) := by
  have g : slot (M,ℓ) i₀.val = (e₀ i₀).val.val := sch.slot _
  rw [fresh,g]
  cases u₁
  · exact (r.more _).light
  exact (r.more _).lightRows

theorem tray_cap :
    effort (a₂) ≤ dim N (Level.count x) u₁ + L + 1 := by
  let g := fun t => (coming (a₂) t).1+1
  have b : size ((a₂).1.1) = L := sch.length
  change (∑ t ∈ range (size ((a₂).1.1)), g t) + 1 ≤ _
  rw [b,← Fin.sum_univ_eq_sum_range]
  have v : ∀ i : Fin L, g i.val = bulk r.sound (e₀ i).val u₁ + 1 := by
    intro i
    have w := (listed (u₁:=u₁) r sch i).2
    rw [Finset.card_image_of_injective _ Fin.val_injective] at w
    exact congrArg (· + 1) w
  simp_rw [v]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  exact Nat.add_le_add_right (Nat.add_le_add_right (total_dim e₀ u₁) L) 1

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
