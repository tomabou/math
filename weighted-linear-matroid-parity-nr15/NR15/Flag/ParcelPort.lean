import NR15.Flag.ParcelBound
import NR15.Flag.ParcelSignal

/-! Restore the omitted pale entries as logical values.
The algorithm reads only the declared physical rectangle.
Unqueried pale entries never require physical computation. -/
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

def setup (M : Fold.Panel F) (ℓ N R : ℕ) (u : Bool) (P : Echo.Book F) : Port F :=
  (((M,ℓ),build ((M,ℓ),N)),(N,R,u),P)
def desired (a : Port F) (ψ : BasisAt F N) (j i : ℕ) :=
  if j < capacity a.2.1 then
    let w := place a (clock a j)
    Probe.row N (Probe.pairAt w.1.1 (Bottom.depth w) i) (if h : j < N then ψ ⟨j,h⟩ else 0)
  else secondary a j i
def intended (a : Port F) (ψ : BasisAt F N) : Grid F :=
  fun j i => if i < Echo.W a.2.1 then raw a j i else desired a ψ j i

local notation "p₁" => ((N,Level.count x,u₁) : Params)
local notation "q₂" => setup M ℓ N (Level.count x) u₁ P
local notation "b₂" => output (q₂)
variable {k : ℕ}

theorem targets (v : k < D (p₁)) :
    Wave.due (b₂) k = min (size (S₀)) (clock (q₂) k) :=
  tab_in 0 (fun j => min (size (S₀)) (clock (q₂) j)) v

theorem accepts :
    Sight.Matches x M ℓ u₁ (b₂) (intended (q₂) ψ) N := by
  refine ⟨rfl,fun j v => ?_,fun j v i t => ?_⟩
  · exact (targets v).trans_le (min_le_left _ _)
  exact (ite_eq_left (show i.val < Echo.W (q₂).2.1 from Sight.in_range t)).symm

include r sch in
theorem place_at (j : Fin L) : place (q₂) j.val = (M,(e₀ j).val.val) :=
  congrArg (fun k => (M,k)) (at_slot r sch j)

end Parcel
end Pass
end Bottom
end NR15.Flag.Ordered
