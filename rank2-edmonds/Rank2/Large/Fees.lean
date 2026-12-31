import Rank2.Large.Each
import Rank2.Large.Augment

/-! Independent budgets for each collection of sparse restrictions,
original rows, and buffered pivot counts. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Bank
open Matrix Finset Cache Residual

variable {B E I : Type} [Fintype B] {s N t a v d d' d'' : ℕ}
  {J J' J'' : B → Finset E} {S S' S'' : B → Finset I}

def fee (N s t a v d d' : ℕ) (S S' : B → Finset I) (J J' : B → Finset E) :=
  ∑ i, ((d'-d)*arriveCost N s a v + ((S' i).card-(S i).card)*directCost N s +
    bill s N t (J i).card (J' i).card)

theorem fee_join (N s t a v : ℕ) (hd : d ≤ d') (hd' : d' ≤ d'')
    (hs : ∀ i, S i ⊆ S' i) (hs' : ∀ i, S' i ⊆ S'' i)
    (hj : ∀ i, J i ⊆ J' i) (hj' : ∀ i, J' i ⊆ J'' i) :
    fee N s t a v d d' S S' J J' + fee N s t a v d' d'' S' S'' J' J'' =
      fee N s t a v d d'' S S'' J J'' := by
  rw [fee,fee,fee,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he := bill_join (card_le_card (hj i)) (card_le_card (hj' i)) s N t
  have h₁ := card_le_card (hs i)
  have h₂ := card_le_card (hs' i)
  have hx : (d'-d)*arriveCost N s a v+(d''-d')*arriveCost N s a v =
      (d''-d)*arriveCost N s a v := by rw [← Nat.add_mul]; congr 1; omega
  have hy : ((S' i).card-(S i).card)*directCost N s+((S'' i).card-(S' i).card)*directCost N s =
      ((S'' i).card-(S i).card)*directCost N s := by rw [← Nat.add_mul]; congr 1; omega
  omega

theorem fee_self (N s t a v d : ℕ) (S : B → Finset I) (J : B → Finset E) :
    fee N s t a v d d S S J J = 0 := by
  simp [fee,bill]

def cap (N s t a v : ℕ) := N*arriveCost N s a v+N*directCost N s+(N/s)*flushCost N t

theorem fee_cap {N : ℕ} [Fintype I] [Fintype E] (hd : d' ≤ N)
    (hi : Fintype.card I ≤ N) (he : Fintype.card E ≤ N) :
    fee N s t a v d d' S S' J J' ≤ Fintype.card B * cap N s t a v := by
  simp only [fee,← card_univ (α := B),← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  unfold cap bill
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans hd))
    (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans ((card_le_univ _).trans hi))))
    (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (Nat.div_le_div_right
      ((card_le_univ _).trans he))))

theorem fee_roll (N s t a v d : ℕ) (S S' : B → Finset I) (J J' : B → Finset E) :
    (∑ i, (22*N + ((S' i).card-(S i).card)*directCost N s +
      bill s N t (J i).card (J' i).card + 4)) =
      Fintype.card B * (22*N+4) + fee N s t a v d d S S' J J' := by
  simp only [fee,Nat.sub_self,zero_smul,Nat.zero_add,← card_univ (α := B),
    ← Nat.nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  omega

theorem fee_extend (N s t a v d k : ℕ) (S : B → Finset I) (J J' : B → Finset E) :
    (∑ i, (k*arriveCost N s a v + bill s N t (J i).card (J' i).card + 4)) =
      Fintype.card B * 4 + fee N s t a v d (d+k) S S J J' := by
  simp only [fee,Nat.add_sub_cancel_left,Nat.sub_self,zero_smul,Nat.add_zero,
    ← card_univ (α := B),← Nat.nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  omega

end Rank2.Large.Bank
