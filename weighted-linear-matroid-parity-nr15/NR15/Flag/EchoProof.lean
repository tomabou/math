import NR15.Flag.EchoBook

/-! Correctness and size certificates for every layer of the
two-pass evaluation, extracted from the archived certificates. -/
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

namespace Echo
open Sight
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable (p : Running r.sound M e₀ y s n G ξ γ ψ L)
    {δ : ℝ} (pos : 0 < δ) {H V : Grid F} {k : ℕ}
local notation "p₁" => ((N,Level.count x,u₁) : Params)

variable {P : Book F} (old : Stored r.sound M y s ℓ P ψ)
local notation "s₂" => ((((p₁),(M,ℓ),H),P) : Cascade F)

include r old

theorem valid (pos : 0 < δ) : safe δ (s₂) := by
  intro j h
  obtain ⟨_,_,_,e⟩ := old
  obtain ⟨L,e,ξ,γ,w,p,_⟩ := e j h
  exact ⟨fits r w p pos,w.length.trans_le (length_cap e)⟩

theorem response : Evaluates x ψ u₁ (D (p₁)) H (reply (s₂)) := by
  obtain ⟨X,b,v,entry⟩ := old
  have a (k : ℕ) (h : k ≤ ℓ) :
      Evaluates x (X k) u₁ (D (p₁)) (values (s₂) k) (climb (s₂) k) := by
    induction k with
    | zero =>
      rw [b]
      intro t _ i _
      exact (Probe.axisAt _).symm
    | succ k ih =>
      obtain ⟨L,e,ξ,γ,w,p,m,c,g⟩ := entry k h
      have u := ih (Nat.le_of_succ_le h)
      rw [coherent (q:=(s₂)) (k:=k) h] at u
      rw [g,climbs]
      exact evaluated r w p m c u
  have w : values (s₂) ℓ = H := first _
  have y := a ℓ le_rfl
  rw [v,w] at y
  exact y

end Echo
end Pass
end Bottom
end NR15.Flag.Ordered
