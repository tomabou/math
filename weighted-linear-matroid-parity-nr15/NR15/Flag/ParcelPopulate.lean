import NR15.Flag.ParcelPale
import NR15.Flag.ParcelDelivery

/-! The physical banks realize the complete specification
of the chronological algorithm. -/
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

local notation "c₁" => inputAt M ℓ N (Level.count x) n P
local notation "d₁" => feed (c₁)
local notation "s₁" => seeds (c₁)

def forms (M : Fold.Panel F) (ℓ R : ℕ) (P : Echo.Book F) (ψ : BasisAt F N) (u : Bool) :=
  let a := setup M ℓ N R u P
  shadows M ℓ N (output a) (intended a ψ)
def duo (M : Fold.Panel F) (ℓ R : ℕ) (P : Echo.Book F) (ψ : BasisAt F N) :=
  (forms M ℓ R P ψ false,forms M ℓ R P ψ true)
local notation "Φ₁" => duo M ℓ (Level.count x) P ψ

theorem requests : Wave.bounded (d₁) N (Level.count x) := by
  intro u
  cases u <;> exact le_rfl

include r sch
theorem timing (j : Fin L) :
    Wave.schedule (d₁) j.val = (schedule (S₀) j.val,offset (R₀) j.val) :=
  at_extra r sch j

include old mov sec
theorem population : Wave.Population r.sound M e₀ n (d₁) ψ (Φ₁) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,sch.slot⟩,?_,?_,?_,?_,?_⟩
  · intro j
    rw [timing r sch]
    exact order r sch j
  · intro j
    exact wanted_trial (u₁:=false) r sch rfl j
  · intro j i g h
    exact wanted_pair (u₁:=false) r sch old mov sec g h
  · intro j i g _
    exact wanted_pair (u₁:=true) r sch old mov sec g i.isLt
  intro j k h
  rw [Wave.pending,timing r sch] at h
  rw [Wave.offset,timing r sch]
  exact wanted_pale (u₁:=true) r sch rfl j h

end Parcel
end Pass
end Bottom
end NR15.Flag.Ordered
