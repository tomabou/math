import NR15.Flag.CoastRemain
/-! Global amortization for all paths of all ranks in one frame
change. Both the inverse and the forward traversal are paid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

namespace Meter
variable {X : Meter p₀} {Y : Meter p₁} {L : Type} {B : Finset L} {ν : L → Fin n}

def Allows (X : Meter p₀) (u : Log) (ν : L → Fin n) (B : Finset L) (N R h : ℕ) :=
  ∀ q, root p₀ q → Debt.PaidThrough (X.rule q) (load N R p₀ q)
    (N*h) (pos p₀ q+1) (cut p₀ u q) (X.time q) (amount p₀ ν B q)

def allowance (N R h d w : ℕ) := (33*(2*logFactor N+1))*(N*R + N*h*d + w)

theorem load_outer (l : n ≤ N) (w : Level.count x ≤ R) (p : Level.Sound n x) :
    ∑ q ∈ roots p, load N R p q ≤ (2*logFactor N+1)*(3*N*R) := by
  have u : logFactor n ≤ logFactor N := Nat.log_mono_right (Nat.add_le_add_right l 2)
  exact (total_load p l w).trans (Nat.mul_le_mul_right _ (by omega))

theorem base_cap (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (u : Log) (σ : Fin n → Fin m) (z : Slot y) : base p₀ p₁ u σ z ≤ pos p₁ z+1 :=
  (card_le_card (filter_subset ..)).trans_eq (count ..)

variable (c : Clean p₀ ν B Z) (b₀ : Allows p₀ X u ν B N R h)
    (l : n ≤ N) (w : Level.count x ≤ R)
include p₀ p₁ a g₀ c b₀ l w

theorem retiring :
    X.spent N R h (cut p₀ u) ≤
      5*((2*logFactor N+1)*(3*N*R)) + 2*losses N R x u Z +
      N*h*((2*logFactor N+1)*#B) := by
  have b := sum_le_sum (s:=roots p₀) (fun q y =>
    released p₀ p₁ g₀ a c (b₀ q (root_iff.mp y)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at b
  have t : logFactor n ≤ logFactor N := Nat.log_mono_right (Nat.add_le_add_right l 2)
  have m := (total_share p₀ ν B).trans
    (Nat.mul_le_mul_right _ (show 2*logFactor n+1 ≤ 2*logFactor N+1 by omega))
  exact b.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (load_outer l w p₀))
    (Nat.mul_le_mul_left _ (total_waste _ _ p₀ u Z g₀))) (Nat.mul_le_mul_left _ m))

theorem change (l' : m ≤ N) (w' : Level.count y ≤ R)
    (t : Matches p₀ p₁ X Y u σ) :
    X.asset N R h + X.spent N R h (cut p₀ u) + Y.spent N R h (base p₀ p₁ u σ) ≤
      Y.asset N R h + allowance N R h #B (losses N R x u Z) := by
  have p := X.combine N R h _ (bound_cut p₀ u)
  have q := Y.divide N R h _ (base_cap p₀ p₁ u σ)
  have e := remaining p₀ p₁ g₀ a t N R h
  have j := retiring p₀ p₁ g₀ a c b₀ l w
  have d := load_outer l' w' p₁
  unfold allowance
  nlinarith only [p,q,e,j,d,
    Nat.zero_le ((2*logFactor N+1) * (N*h*#B)),Nat.zero_le (losses N R x u Z),
    Nat.zero_le (logFactor N * losses N R x u Z)]

end Meter
end NR15.Flag.Aux.Ridge

