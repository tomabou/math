import FastLDMI.Armed.Count

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {G H : Charge V K} {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

theorem credit_sum (z : Sane C m) (r : (C ∩ D).Nonempty) :
    ∑ h ∈ sons C m, (credit (part C m h ∩ D) + extra (C ∩ D) 1 (part C m h ∩ D)) ≤
      credit (C ∩ D) := by
  have g := grouped z D (fun _ => (1:ℤ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at g
  have u := debit_sum z r
  simp only [debit,sum_sub_distrib,← mul_sum,← g] at u
  rw [sum_add_distrib,credit_live r]
  omega

def price (B t : ℕ) (C : Finset V) := 20 * (C.card : ℤ) + 2 * (t : ℤ) * B

theorem price_mono (b : C ⊆ J) (B t : ℕ) : price B t C ≤ price B t J := by
  have := card_le_card b
  unfold price; omega

theorem price_pos (B t : ℕ) (C : Finset V) : 0 ≤ price B t C := by
  unfold price; positivity

theorem funds (z : Sane C m) (r : (C ∩ D).Nonempty) (B t : ℕ) :
    ∑ h ∈ sons C m, price B t (part C m h) *
      (credit (part C m h ∩ D) + extra (C ∩ D) 1 (part C m h ∩ D)) ≤
      price B t C * credit (C ∩ D) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (credit_sum z r) (price_pos B t _))
  rw [mul_sum]
  exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (price_mono (smaller ..) B t)
    (add_nonneg (credit_nonneg _) (extra_nonneg ..))

theorem total_eq (v : ∀ E ⊆ C, ∀ h f, G E h f = H E h f) (x : Store V K) :
    total G C x = total H C x :=
  sum_congr rfl fun _ _ => tally_congr (fun E g => v E (g.trans (smaller ..))) _ _

theorem total_empty (v : ∀ E ⊆ C, ∀ h f, G E h f = 0) (x : Store V K) :
    total G C x = 0 :=
  sum_eq_zero fun _ _ => tally_zero (fun E g => v E (g.trans (smaller ..))) _ _


end
end FastLDMI.Armed
