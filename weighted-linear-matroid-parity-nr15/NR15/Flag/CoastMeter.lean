import NR15.Flag.CoastRelease
/-! A numerical path valuation. Only its witness role depends
on the choice of the physical and the two flag traversals. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

structure Meter (p : Level.Sound n x) where
  time : Slot x → ℕ → ℕ
  rule : Slot x → Debt.Rule
  regular : ∀ q, Debt.Slots (time q) (pos p q+1)

namespace Meter

variable (A : Meter p)
def costs (N R h : ℕ) (q : Slot x) (i j : ℕ) :=
  Debt.value (A.rule q) (load N R p q) (N*h) (A.time q i) (A.time q j - A.time q i)
def full (N R h : ℕ) (q : Slot x) := A.costs N R h q 0 (pos p q+1)
def first (N R h : ℕ) (b : Slot x → ℕ) (q : Slot x) := A.costs N R h q 0 (b q)
def last (N R h : ℕ) (b : Slot x → ℕ) (q : Slot x) := A.costs N R h q (b q) (pos p q+1)
def asset (N R h : ℕ) := ∑ q ∈ roots p, A.full N R h q
def retained (N R h : ℕ) (b : Slot x → ℕ) := ∑ q ∈ roots p, A.first N R h b q
def spent (N R h : ℕ) (b : Slot x → ℕ) := ∑ q ∈ roots p, A.last N R h b q

theorem zero (b : Slot x → ℕ) (v : b q = 0) : A.first N R h b q = 0 := by
  simp [first,costs,v]

theorem bound (g : Ordered.Growing n x 0) (v : tall N R h H n x) (w : 0 < N)
    (l : n ≤ N) (d : Level.count x ≤ R) :
    A.asset N R h ≤ 2*span H h * ((2*logFactor n+1)*(3*N*R)) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (total_load p l d))
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  have t := short g v w p q
  rw [count] at t
  apply le_trans (Debt.ceiling ..)
  apply Nat.mul_le_mul_right
  have y := (A.regular q).total
  omega

theorem combine (N R h : ℕ) (b : Slot x → ℕ) (m : ∀ q, b q ≤ pos p q+1) :
    A.asset N R h ≤ A.retained N R h b + A.spent N R h b := by
  unfold retained spent
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q _
  have t := (A.regular q).mono (m q) le_rfl
  have a := Debt.combine (A.rule q) (load N R p q) (N*h) 0 (A.time q (b q))
    (A.time q (pos p q+1)-A.time q (b q))
  rw [Nat.add_sub_of_le t,Nat.zero_add] at a
  simp only [full,first,last,costs,(A.regular q).start,Nat.sub_zero]
  exact a

theorem divide (N R h : ℕ) (b : Slot x → ℕ) (m : ∀ q, b q ≤ pos p q+1) :
    A.retained N R h b + A.spent N R h b ≤ A.asset N R h + ∑ q ∈ roots p, load N R p q := by
  unfold retained spent asset
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro q _
  have t := (A.regular q).mono (m q) le_rfl
  have a := Debt.divide (A.rule q) (load N R p q) (N*h) 0 (A.time q (b q))
    (A.time q (pos p q+1)-A.time q (b q))
  rw [Nat.add_sub_of_le t,Nat.zero_add] at a
  simp only [full,first,last,costs,(A.regular q).start,Nat.sub_zero]
  exact a

end Meter
end NR15.Flag.Aux.Ridge

