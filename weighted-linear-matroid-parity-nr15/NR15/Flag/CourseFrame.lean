import NR15.Flag.CourseBill

/-! Boundary invariant for the outer iteration of levels. -/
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

structure Finished (b₀ : Level.Sound N x) (M : Fold.Panel F) (y : Publication F N (Fin m))
    (s : Fin N → ℤ) (ℓ : ℕ) (z : State F)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N) : Prop where
  room : max N m ≤ z.1
  leaves : Identifies M z.2.1.1.2 m
  ready : ∀ a, lev b₀ a < ℓ → Printed x y s (top a) (hub b₀ a) (z.2.1.1.1 a.val)
    z.2.1.1.2 z.1 (limit b₀ a) (ξ a) (γ a)
  surface : Moving b₀ ℓ ξ ψ
  secured : Secured b₀ ℓ ξ
  book : Echo.Stored b₀ M y s ℓ z.2.2 ψ

theorem fresh :
    Finished b₀ M y s 0 (beginWith (x₁)) (fun _ => axis F) (fun _ _ => 0) (axis F) := by
  refine ⟨?_,fun j h => tab_in _ _ h,fun _ h => (Nat.not_lt_zero _ h).elim,?_,
    fun _ h => (Nat.not_lt_zero _ h).elim,Echo.empty _⟩
  · change max N m ≤ N+m
    omega
  exact ⟨fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem prepare (current : Finished b₀ M y s ℓ z ξ γ ψ) (e : Fin L ≃ Bucket b₀ ℓ) :
    Running b₀ M e y s z.1 z.2.1 ξ γ ψ 0 := by
  refine ⟨Nat.zero_le _,current.room,current.leaves,?_,
    fun i => current.surface.front (e i).property,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  intro a h
  rcases h with l|⟨j,k,_⟩
  · rw [address,Nat.mul_zero,Nat.add_zero]
    exact current.ready a l
  exact (Nat.not_lt_zero _ k).elim

theorem inherit_map (m : Moving b₀ ℓ ξ ψ) (v : Extends e 0 G ξ γ G' ξ' γ') :
    Moving b₀ ℓ ξ' ψ :=
  ⟨m.idle,fun i a l g h => (m.atTop i a l g h).trans
    (congrFun (v.prior a (.inl l)).2.1 i)⟩

end Course
end Pass
end Bottom
end NR15.Flag.Ordered
