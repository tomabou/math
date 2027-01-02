import NR15.Flag.WaveBudget

/-! Each branch can simultaneously afford both filtering scans,
both replay actions, and every leaf not exceeding one slot. -/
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

namespace Wave
variable {Q : Feed F} {Φ : Duo (Forms F N)} {V : Duo (Grid F)}
    {δ : ℝ} {j₂ j₃ : ℕ}

variable {a₀ b₁ c₁ d₁ : ℕ}
    (p : Population b₀ M e n Q ψ Φ) (pos : 0 < δ)


def budget (δ : ℝ) (e : Fin L ≃ Bucket b₀ ℓ) (Q : Feed F) (a b : ℕ) :=
  weight δ e Q a b + reserve δ b₀ Q

include pos

theorem marginals (e : Fin L ≃ Bucket b₀ ℓ) (Q : Feed F) (a b : ℕ) :
    (∑ i ∈ Ico a b, fare δ e i) + (3*(N:ℝ)+1) ≤ budget δ e Q a b ∧
    ∀ u, tariff δ b₀ Q u a b + basis δ N (Level.count x) u +
      (bank Q u).1 ≤ budget δ e Q a b := by
  have j := paid_pos pos e a b
  have l := tariff_pos pos b₀ Q false a b
  have h := tariff_pos pos b₀ Q true a b
  have p := basis_pos pos N (Level.count x) true
  have q := basis_pos pos N (Level.count x) false
  have f := Nat.cast_nonneg (α:=ℝ) (bank Q false).1
  have g := Nat.cast_nonneg (α:=ℝ) (bank Q true).1
  have w := Nat.cast_nonneg (α:=ℝ) N
  unfold budget reserve fixedPart weight
  constructor
  · linarith only [l,h,p,q,f,g]
  intro u
  cases u <;> linarith only [l,h,p,q,f,g,w,j]

theorem budget_floor (e : Fin L ≃ Bucket b₀ ℓ) (Q : Feed F) (a b : ℕ) :
    1 ≤ budget δ e Q a b := by
  refine le_trans ?_ (marginals pos e Q a b).1
  exact le_add_of_nonneg_of_le (paid_pos pos _ _ _) (le_add_of_nonneg_left (by positivity))

theorem leaf_cost (i : Fin L) (e : Fin L ≃ Bucket b₀ ℓ) (Q : Feed F) :
    slotCost δ b₀ (e i).val + (3*(N:ℝ)+1) ≤ budget δ e Q i.val (i.val+1) := by
  have h := (marginals pos e Q i.val (i.val+1)).1
  have z : Ico i.val (i.val+1) = {i.val} := by ext j; simp
  rw [z,sum_singleton,fare,dite_eq_left i.isLt] at h
  exact h

theorem replay_cost (h : a₀ ≤ b₁) (v : b₁ ≤ c₁) :
    Patch.fee δ (allowance N (Level.count x) u₁) (quota (Level.count x))
      (ids (bank Q u₁) b₁ c₁).1 (b₁-a₀) ≤ budget δ e Q a₀ c₁ := by
  refine le_trans ?_ ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    ((marginals pos e Q a₀ c₁).2 u₁))
  rw [length]
  unfold Patch.fee Script.bill
  change basis δ N (Level.count x) u₁ * _ ≤ _ + _
  rw [tariff,← mul_add_one]
  apply mul_le_mul_of_nonneg_left _ (basis_pos pos _ _ _)
  have s := split (bank Q u₁) h v
  exact add_le_add_left (add_le_add (Nat.cast_le.mpr (by omega))
    (Nat.cast_le.mpr (Nat.sub_le_sub_right v _))) _

end Wave
end Pass
end Bottom
end NR15.Flag.Ordered
