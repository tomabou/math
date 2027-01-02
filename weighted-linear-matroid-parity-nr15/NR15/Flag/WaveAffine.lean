import NR15.Flag.WaveTree

/-! Sum local solver costs before taking any dimensional
bounds. Their dependence on both increments is affine. -/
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


def linear (δ : ℝ) (N R : ℕ) (u v w : ℝ) :=
  2*N*u + (((N:ℝ)+1)*(v+2*u)+(w+2*u)*((R:ℝ)+1))*NR15.Root.TF.scale N +
  (N*u + 2*w + w*((R:ℝ)+1)) +
  60*Script.fee δ (dark_limit N R) 1*(3*w+2*u)

theorem linear_slot (a : Fold.Slot x) :
    slotCost δ b₀ a = linear δ N (Level.count x) 1 (bulk b₀ a true) (bulk b₀ a false) := by
  unfold slotCost price sideSize darkSize tailCost Script.bill linear bulk shade
  simp only [ite_true,Bool.false_eq_true,ite_false]
  push_cast
  ring

theorem linear_sum (δ : ℝ) (e : Fin L ≃ Bucket b₀ ℓ) :
    ∑ i : Fin L, slotCost δ b₀ (e i).val =
      linear δ N (Level.count x) L (∑ i, bulk b₀ (e i).val true)
        (∑ i, bulk b₀ (e i).val false) := by
  simp only [linear_slot,linear]
  simp only [sum_add_distrib,← mul_sum,← sum_mul]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem fares (δ : ℝ) (e : Fin L ≃ Bucket b₀ ℓ) :
    ∑ i ∈ Ico 0 L, fare δ e i = ∑ i : Fin L, slotCost δ b₀ (e i).val := by
  rw [Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [fare,dite_eq_left i.isLt]

include pos in
theorem all_fares (e : Fin L ≃ Bucket b₀ ℓ) :
    ∑ i ∈ Ico 0 L, fare δ e i ≤
      linear δ N (Level.count x) (quota (Level.count x)) (Level.count x) N := by
  rw [fares,linear_sum]
  have y : ∑ i, bulk b₀ (e i).val true ≤ Level.count x := total_dim e true
  have z : ∑ i, bulk b₀ (e i).val false ≤ N := total_dim e false
  have h := length_cap e
  have l : 0 ≤ Script.fee δ (dark_limit N (Level.count x)) 1 :=
    zero_le_one.trans (Script.amount pos)
  unfold linear
  gcongr <;> first | exact_mod_cast y | exact_mod_cast z

end Wave
end Pass
end Bottom
end NR15.Flag.Ordered
