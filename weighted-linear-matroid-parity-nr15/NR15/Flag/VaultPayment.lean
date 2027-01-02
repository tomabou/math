import NR15.Flag.VaultSummary
import NR15.Flag.VaultRoot

/-! Linear-times-rank work, up to logarithms, for reading out
all active arm labels. -/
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

def bill (N R : ℕ) := ((N:ℝ)+1)*((quota R:ℝ)+visits N R+1)
theorem floor (N R : ℕ) : 1 ≤ bill N R :=
  one_le_mul_of_one_le_of_one_le (by simp) (le_add_of_nonneg_left (by positivity))

include r done
theorem limits (a : Fold.Slot x) :
    Bundle.count (card (q₁) a.val).1 ≤ N := by
  obtain ⟨d,θ,p,_⟩ := done.all a
  have q := Fintype.card_le_of_injective θ p.pos.inj
  have h : d.n+1 ≤ N := by simpa [Ledger.Slot] using q
  exact p.stores.len.trans_le ((Nat.le_succ d.n).trans h)

theorem fits : Fits ((q₁),N,visits N (Level.count x)) (bill N (Level.count x)) := by
  have l : (cap (q₁):ℝ) ≤ quota (Level.count x) :=
    Nat.cast_le.mpr ((length r).trans_le (Fold.cap r.sound))
  refine ⟨floor _ _,?_,?_,?_⟩
  · change (cap (q₁):ℝ)*((N:ℝ)+1) ≤ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (l.trans ((le_add_of_nonneg_right
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))) (by positivity)
  · intro k h
    exact limits r done ⟨k,h.trans_eq (length r)⟩
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl) (by positivity) (by positivity)

end Vault
end Pass
end Bottom
end NR15.Flag.Ordered
