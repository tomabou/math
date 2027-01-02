import NR15.Flag.ParcelWants

/-! Every additional pale query has its own deadline and
has already had the current pivot removed. -/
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

local notation "Φ₂" => shadows M ℓ N (b₂) (intended (q₂) ψ)

include r sch
theorem wanted_pale (f₁ : u₁ = true) (i₀ : Fin L) (v₀ : t < extra (S₀) i₀.val) :
    Wave.Wants (b₂) (Φ₂) i₀.val (offset (R₀) i₀.val+t)
      (Direct.erase (hub r.sound (e₀ i₀).val)
      (paleAsk (M,(e₀ i₀).val.val,schedule (S₀) i₀.val) N t)) := by
  obtain ⟨y,v,h⟩ := at_pale r sch i₀ v₀
  have g : capacity (p₁) ≤ offset (R₀) i₀.val+t := by subst u₁; exact y
  have a : clock (q₂) (offset (R₀) i₀.val+t) = i₀.val := by
    rw [clock,ite_eq_right
      (show ¬ offset (R₀) i₀.val+t < capacity (q₂).2.1 from g.not_gt)]
    subst u₁
    exact h
  have b : offset (R₀) i₀.val+t < D (p₁) := by subst u₁;exact v
  apply wanted r sch b a
  intro j
  have w : Bottom.pivot (M,(e₀ i₀).val.val) = (hub r.sound (e₀ i₀).val).val := by
    have f := Sight.index r sch i₀
    rw [rawPivot,at_slot r sch] at f
    exact f
  rw [secondary_read g b,secondary,a,place_at r sch,w,Direct.reads,paleAsk,Probe.axisAt]
  have e : (q₂).1.2.1.2 i₀.val = (schedule (S₀) i₀.val,offset (R₀) i₀.val) :=
    at_extra r sch i₀
  simp only [e,Fin.val_inj,Nat.add_sub_cancel_left]
  subst u₁
  rfl

end Parcel
end Pass
end Bottom
end NR15.Flag.Ordered
