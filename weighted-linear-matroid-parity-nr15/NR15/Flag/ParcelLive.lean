import NR15.Flag.ParcelPopulate

/-! The concrete state at time zero meets all input
conditions of the chronological solver. -/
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

local notation "Φ₁" => duo M ℓ (Level.count x) P ψ
variable {δ : ℝ} (pos : 0 < δ)

include r sch old
theorem safe (pos : 0 < δ) : Ready δ (c₁) := by
  refine ⟨bounded r sch,fun u => ⟨?_,?_,?_⟩⟩
  · exact Echo.valid (u₁:=!u) (H:=probe (setup M ℓ N (Level.count x) u P)) r old pos
  · exact Echo.valid (u₁:=u)
      (H:=cut (bankAt (c₁) u) (Echo.W (params (c₁) u))) r old pos
  exact (tray_cap (u₁:=u) (n:=n) (B:=bankAt (c₁) u) (V:=Echo.reply (again (c₁) u))
    r sch).trans (Nat.add_le_add_right (Nat.add_le_add_left (length_cap e₀) _) _)

include mov sec
theorem present (u₁ : Bool) :
    Wave.Loaded e₀ n ξ γ ψ u₁ (bankAt (c₁) u₁) (forms M ℓ (Level.count x) P ψ u₁)
      0 L (prefill (trayAt (c₁) u₁)) := by
  have w := Echo.response (u₁:=u₁) (H:=cut (bankAt (c₁) u₁)
    (dim N (Level.count x) u₁)) r old
  exact Sight.loaded r sch
    (accepts (M:=M) (ℓ:=ℓ) (N:=N) (P:=P) (x:=x) (u₁:=u₁) (ψ:=ψ))
    mov sec w

theorem live :
    Wave.Live e₀ n ξ γ ψ (d₁) (Φ₁) 0 L (s₁) := by
  intro u
  cases u
  · exact present r sch old mov sec false
  exact present r sch old mov sec true

end Parcel
end Pass
end Bottom
end NR15.Flag.Ordered
