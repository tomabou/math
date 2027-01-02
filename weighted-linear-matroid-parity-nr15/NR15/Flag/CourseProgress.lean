import NR15.Flag.CourseFrame

/-! The chronological solver creates the next archived
level and advances the logical surface map. -/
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

namespace Course
open Sight
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
    {δ : ℝ} (pos : 0 < δ) {z z' : State F}
local notation "x₁" => ((M,N,Level.count x,m) : Task F)

variable (current : Finished r.sound M y s ℓ z ξ γ ψ)
include light r sch calendar grows current

theorem extend (p : Running r.sound M e₀ y s z.1 G' ξ' γ' ψ L)
    (h : Extends e₀ 0 z.2.1 ξ γ G' ξ' γ') :
    Finished r.sound M y s (ℓ+1) (storeAt (x₁) ℓ z G') ξ' γ' (rise e₀ ψ ξ') := by
  have b := Sight.secured light r sch calendar grows p
  have v := Echo.append r sch p current.book (inherit_map current.surface h) b
  have w : size (M,ℓ) = L := sch.length
  refine ⟨?_,p.leaves,?_,Sight.next sch current.surface h,b,v⟩
  · exact p.room.trans (Nat.le_add_right _ _)
  intro a t
  change Printed _ _ _ _ _ _ _ (address N z.1 (size (M,ℓ))) _ _ _
  rw [w]
  exact p.ready a (completed e₀ t)

include pos ok
theorem solve_level (small : ℓ < count N) :
    ∃ z' ξ' γ' ψ', Step J δ (((x₁),ℓ),z) z' (fare δ N (Level.count x)) ∧
      Finished r.sound M y s (ℓ+1) z' ξ' γ' ψ' := by
  have f := current.surface
  have b := current.secured
  have o := current.book
  have q := Parcel.population (n:=z.1) r sch o f b
  have g := Parcel.live (γ:=γ) (n:=z.1) r sch o f b
  obtain ⟨Y,a,d,v,p,h⟩ := Wave.launch light r ok calendar grows pos sch q
    (prepare current e₀) g Parcel.requests
  refine ⟨_,_,_,_,⟨Y,⟨Parcel.safe r sch o pos,rates pos small.le,?_⟩,rfl⟩,
    extend light r sch calendar grows current p h⟩
  obtain ⟨k,W,m,u,w,f⟩ := v
  exact ⟨k.trans (le_max_right _ _),W,m,u,w,f.trans (le_max_right _ _)⟩

end Course
end Pass
end Bottom
end NR15.Flag.Ordered
