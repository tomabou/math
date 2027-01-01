import FastLDMI.Window.Bound.Pair

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Bound
open Cost
variable {X : Sheet V K} {E₁ : Data V K} {z₁ : Trace V} {w₁ : V → Record V} {q₁ : V → ℤ}

variable (a₀ : Before C z E D g w) (x₀ : Checkpoint C z E M q c p κ s t y w g keep X)
  (a₁ : After D t X g m q E₁ z₁ w₁ q₁)

def balance (E : Data V K) (z : Trace V) (w : V → Record V) (q : V → ℤ) :=
  ∑ i, ∑ j, bit (Credit E z w q i j)

theorem balance_le (E : Data V K) (z : Trace V) (w : V → Record V) (q : V → ℤ) :
    balance E z w q ≤ Fintype.card V * Fintype.card V := by
  have h := sum_le_sum (s := univ (α := V)) fun i _ =>
    sum_le_sum (s := univ (α := V)) fun j _ => bit_le (Credit E z w q i j)
  simpa [balance] using h

theorem bit_eq (a : Prop) [Decidable a] : bit a = (if a then 1 else 0) := by
  unfold bit; split <;> simp_all

theorem sum_bit (s : Finset V) : (∑ j : V, bit (j ∈ s)) = s.card := by
  simp_rw [bit_eq]
  simp

theorem sum_cases (t : State V K) (q : V → ℤ) :
    (∑ i, ∑ j, bit ((i,j) ∈ pairs q t)) = (pairs q t).card := by
  rw [← sum_product univ univ (fun x => bit (x ∈ pairs q t)),univ_product_univ]
  exact sum_bit _

theorem sum_delayed (D : Data V K) (s : State V K) (q : V → ℤ) (k : V → ℕ) :
    (∑ i, ∑ j, bit (Delayed D s q k i j)) = ∑ j, dormant D s q k j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold dormant scans
  by_cases m : s.mode j = .off <;> by_cases a : k j < 1 ∧ D.c j ≠ 0
  all_goals simp only [Delayed,m,a,true_and,false_and,not_true_eq_false,not_false_eq_true,
    if_true,if_false]
  all_goals simp [bit_eq,paired,Finset.sum_boole]
  simp [a.2]

private theorem sum_except (r l : Finset V) :
    (∑ i, ∑ j, 3*(bit (i ∈ r)+bit (j ∈ r)+bit (j ∈ l))) =
      3*Fintype.card V*(2*r.card+l.card) := by
  simp only [← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,sum_bit]
  ring

include a₀ x₀ a₁

theorem amortize (o : Main E) :
    balance E₁ z₁ w₁ q₁ + (pairs q t).card +
      (∑ j, dormant D s q (headCut C y keep w) j) ≤
    balance E z w q + 3*Fintype.card V*(2*(fresh C z E s t).card+(light D keep).card) := by
  have e := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
    fun j _ => pair a₀ x₀ a₁ o i j
  simp only [sum_add_distrib,sum_delayed,sum_except,sum_cases] at e
  exact e

end Bound

end
end FastLDMI.Gliding
