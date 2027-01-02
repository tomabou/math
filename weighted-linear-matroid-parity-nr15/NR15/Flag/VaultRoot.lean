import NR15.Flag.VaultTiny

/-! Recover a valid tagged ledger for every active physical
root, including the binary components. -/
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

namespace Vault
open Sight Course
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
    {δ : ℝ} (pos : 0 < δ) {z z' : Course.State F}
local notation "x₁" => ((M,N,Level.count x,m) : Task F)

variable (done : Course.Finished r.sound M y s (Course.count N) z ξ γ ψ)
local notation "q₁" => ((M,z) : Shelf F)

variable {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
    {T : Set H} {k : H}
    (stack : Stacked R x P)
    [Fintype U]
    (q : Calendar A τ f pay s R (evalAt N x.1.1.1.2) (piles N x) P T Q)
    (safe : Safe Q T)
    (eq : ∀ i, y 0 i = Q (R.ofAxis i))

include light r done stack q safe eq
theorem issued (k : H) (u : k ∈ T) :
    ∃ d : Ledger F N (Fin m), ∃ θ, Registered x y s M z ψ (R.hub k) d θ := by
  by_cases w : Wide x (R.hub k)
  · exact broad r done w
  obtain ⟨d,h,b⟩ := Calendar.short r q safe (Slice.start stack) eq u (Nat.zero_le _) w
  obtain ⟨θ,g⟩ := binary light r done w h b
  exact ⟨d,θ,g⟩

omit light done q safe in
theorem Registered.retrieve {θ : d.Slot → Fin N}
    (u : Registered x y s M z ψ (R.hub k) d θ) :
    d.Valid (Q k) (R.hub k) (evalAt N x.1.1.1.2) s ∧ d.Ranked (Q k) (R.hub k) :=
  u.valid.retrieve r.sound.own r.sums (Slice.start stack) eq

end Vault
end Pass
end Bottom
end NR15.Flag.Ordered
