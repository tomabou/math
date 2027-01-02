import NR15.Flag.WavePopulation

/-! A timestamp contributes its local solve and the weight of
all rows it receives. The remainder at an internal node is
independent of the interval and covers the complete value scan. -/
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


def basis (δ : ℝ) (N R : ℕ) (u : Bool) :=
  60 * Script.fee δ (allowance N R u) (quota R)
def tariff (δ : ℝ) (_b₀ : Level.Sound N x) (Q : Feed F) (u : Bool) (a b : ℕ) :=
  basis δ N (Level.count x) u * ((#(live (bank Q u) a b):ℝ) + ((b-a:ℕ):ℝ))
def fare (δ : ℝ) (e : Fin L ≃ Bucket b₀ ℓ) (i : ℕ) :=
  if h : i < L then slotCost δ b₀ (e ⟨i,h⟩).val else 0
def weight (δ : ℝ) (e : Fin L ≃ Bucket b₀ ℓ) (Q : Feed F) (a b : ℕ) :=
  (∑ i ∈ Ico a b, fare δ e i) + tariff δ b₀ Q false a b + tariff δ b₀ Q true a b
def fixedPart (δ : ℝ) (_b₀ : Level.Sound N x) (Q : Feed F) (u : Bool) :=
  basis δ N (Level.count x) u + (bank Q u).1
def reserve (δ : ℝ) (b₀ : Level.Sound N x) (Q : Feed F) :=
  fixedPart δ b₀ Q false + fixedPart δ b₀ Q true + (3*(N:ℝ)+1)
def toll (δ : ℝ) (e : Fin L ≃ Bucket b₀ ℓ) (Q : Feed F) (a b d : ℕ) :=
  ((d:ℝ)+1)*weight δ e Q a b + ((2:ℝ)^(d+1)-1)*reserve δ b₀ Q

theorem tariff_split (h : a₀ ≤ b₁) (v : b₁ ≤ c₁) :
    tariff δ b₀ Q u₁ a₀ c₁ = tariff δ b₀ Q u₁ a₀ b₁ + tariff δ b₀ Q u₁ b₁ c₁ := by
  unfold tariff
  rw [split _ h v,show c₁-a₀=(b₁-a₀)+(c₁-b₁) by omega]
  push_cast
  ring

theorem weight_split (h : a₀ ≤ b₁) (v : b₁ ≤ c₁) :
    weight δ e Q a₀ c₁ = weight δ e Q a₀ b₁ + weight δ e Q b₁ c₁ := by
  unfold weight
  rw [← sum_Ico_consecutive _ h v,tariff_split h v,tariff_split (u₁:=true) h v]
  ring

theorem toll_split (h : a₀ ≤ b₁) (v : b₁ ≤ c₁) :
    toll δ e Q a₀ c₁ (d₁+1) = toll δ e Q a₀ b₁ d₁ +
      (weight δ e Q a₀ c₁ + reserve δ b₀ Q) + toll δ e Q b₁ c₁ d₁ := by
  unfold toll
  rw [weight_split h v,pow_succ _ (d₁+1)]
  push_cast
  ring

include pos

theorem basis_pos (N R : ℕ) (u : Bool) : 0 ≤ basis δ N R u :=
  mul_nonneg (by norm_num) (zero_le_one.trans (Script.amount pos))

theorem tariff_pos (b₀ : Level.Sound N x) (Q : Feed F) (u : Bool) (a b : ℕ) :
    0 ≤ tariff δ b₀ Q u a b :=
  mul_nonneg (basis_pos pos _ _ _) (by positivity)

theorem slot_pos (b₀ : Level.Sound N x) (a : Fold.Slot x) : 0 ≤ slotCost δ b₀ a :=
  add_nonneg (by positivity) ((tail_lower pos).trans' (by positivity))

theorem paid_pos (e : Fin L ≃ Bucket b₀ ℓ) (a b : ℕ) :
    0 ≤ ∑ i ∈ Ico a b, fare δ e i := by
  apply sum_nonneg
  intro i m
  unfold fare; split
  · exact slot_pos pos _ _
  exact le_rfl

theorem weight_pos (e : Fin L ≃ Bucket b₀ ℓ) (Q : Feed F) (a b : ℕ) :
    0 ≤ weight δ e Q a b :=
  add_nonneg (add_nonneg (paid_pos pos _ _ _) (tariff_pos pos _ _ _ _ _))
    (tariff_pos pos _ _ _ _ _)

end Wave
end Pass
end Bottom
end NR15.Flag.Ordered
