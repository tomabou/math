import NR15.Flag.SightTrayCap

/-! All subsequent insertions live above the current row's
wire interval. -/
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

local notation "dest" => (address N n i₀.val + i.val)

theorem pour_off (a : Tray F) {w : ℕ} (m : w < base a t) :
    pour a k t Y w = Y w := by
  rw [pour]
  rw [scatter_off (fun _ _ => ne_of_lt (m.trans_le (Nat.le_add_right _ _))),
    Sight.insert]
  exact store_other _ _ (m.trans_le (Nat.le_add_right _ _)).ne

include r sch small
theorem retained :
    prefill (a₂) k (dest) = beginAt (a₂) k (i₀.val+1) (dest) := by
  have b : size ((a₂).1.1) = L := sch.length
  rw [prefill,tab_in _ _ (show k < (a₂).2.2.1.1 from small),b]
  suffices w : ∀ t, i₀.val+1 ≤ t → beginAt (a₂) k t (dest) =
      beginAt (a₂) k (i₀.val+1) (dest) from w L i₀.isLt
  intro t e
  induction e with
  | refl => rfl
  | @step t g ih =>
    have f : dest < base (a₂) t := by
      have l : address N n (i₀.val+1) ≤ address N n t := address_mono g
      rw [address_step,advance] at l
      change _ < address N n t
      omega
    rw [nextAt,pour_off _ f,ih]

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
