import NR15.Flag.ParcelRecall

/-! The raw matrix on the visible rectangle and the logical
completion agree with the required pair functional. -/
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

namespace Parcel
open Sight Echo
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable {H V : Grid F} {P : Echo.Book F}
local notation "S₀" => ((M,ℓ) : Site F)
local notation "R₀" => (((S₀),N) : Root F)
local notation "P₀₀" => build (R₀)
local notation "p₁" => ((N,Level.count x,u₁) : Params)
local notation "q₂" => setup M ℓ N (Level.count x) u₁ P
local notation "b₂" => output (q₂)
variable {k : ℕ}


variable (old : Echo.Stored r.sound M y s ℓ P ψ)
    (mov : Moving r.sound ℓ ξ ψ) (sec : Secured r.sound ℓ ξ)

theorem used (g : i.val < capacity (p₁)) (h : j.val < Echo.W (p₁)) :
    intended (q₂) ψ i.val j.val = Echo.reply (call (q₂)) j.val i.val := by
  have v : raw (q₂) i.val j.val = _ := rectangle_in
    (fun j i => if j < capacity (p₁) then Echo.reply (call (q₂)) i j
      else secondary (q₂) j i) (g.trans_le (provided _ _ _)) h
  rw [intended,ite_eq_left (show j.val < Echo.W (q₂).2.1 from h),v,ite_eq_left g]

theorem secondary_read (g : capacity (p₁) ≤ k) (v : k < Echo.D (p₁)) :
    intended (q₂) ψ k j.val = secondary (q₂) k j.val := by
  rw [intended]
  by_cases h : j.val < Echo.W (q₂).2.1
  · rw [ite_eq_left h]
    have y : raw (q₂) k j.val = _ := rectangle_in
      (fun j i => if j < capacity (p₁) then Echo.reply (call (q₂)) i j
        else secondary (q₂) j i) v h
    rw [y,ite_eq_right g.not_gt]
  rw [ite_eq_right h,desired,ite_eq_right (show ¬k < capacity (q₂).2.1 from g.not_gt)]

include r sch old mov sec
theorem primary (v : i ∈ Light r.sound (e₀ i₀).val) (g : i.val < capacity (p₁)) :
    intended (q₂) ψ i.val j.val =
      Probe.row N (Probe.pairAt M.1 (Bottom.depth (M,(e₀ i₀).val.val)) j.val) (ψ i) := by
  by_cases h : j.val < Echo.W (q₂).2.1
  · have w := Echo.response (u₁:=!u₁) (H:=probe (q₂)) r old
      _ (columns (u₁:=u₁) (x:=x) h) i (invert g)
    rw [used (u₁:=u₁) (x:=x) g h]
    exact w.trans (source r sch mov sec v g h)
  rw [intended,ite_eq_right h,desired,
    ite_eq_left (show i.val < capacity (q₂).2.1 from g),
    promised r sch v g,place_at r sch,dite_eq_left i.isLt]

end Parcel
end Pass
end Bottom
end NR15.Flag.Ordered
