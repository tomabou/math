import FastLDMI.DTree.Budget

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The total local work of a pass -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

variable {M f₀ : ℕ} {U : ℝ}

omit [DecidableEq T] [DecidableEq R] [DecidableEq V] [Fintype T] [Fintype R] in
theorem rows_len (p : Layout g T R) :
    ∑ j, (p.rows j).len = Fintype.card V := by
  simp only [Index.length]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv g)

omit [DecidableEq T] [DecidableEq R] [DecidableEq V] [Fintype T] [Fintype R] in
theorem charge (p : Layout g T R) (w : Finset I)
    (u : 0 < M) (h : b ≤ M) :
    (∑ j ∈ w, (localFee n b (p.rows j).len:ℝ)) ≤
      ((600*(n+1)*(Fintype.card V+2*M*w.card):ℕ):ℝ) := by
  have a := (sum_le_sum_of_subset (f:=fun j => (p.rows j).len)
    (subset_univ w)).trans (rows_len p).le
  have e : ∑ j ∈ w, localFee n b (p.rows j).len ≤
      600*(n+1)*(Fintype.card V+2*M*w.card) := by
    unfold localFee
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_left
    nlinarith [Nat.mul_le_mul_left w.card (show b+1 ≤ 2*M by omega)]
  exact_mod_cast e

def debit (U : ℝ) (n A M k : ℕ) := U * ((2000*(n+1)*(A+1+M*k):ℕ):ℝ)

omit [DecidableEq T] [DecidableEq R] [DecidableEq V] [Fintype T] [Fintype R] in
theorem pass_charge (p : Layout g T R) (sc : Scale C D ε n M U) (e : Width n b)
    (w : Finset I) (t : f₀*b ≤ w.card) :
    4 + (∑ j ∈ w, (localFee n b (p.rows j).len:ℝ)) +
        f₀*refresh C D ε n b ≤ debit U n (Fintype.card V) M w.card := by
  have a := charge p (n:=n) w sc.positive (sc.width_le e)
  have s := sc.stack e t
  let x := 600*(n+1)*(Fintype.card V+2*M*w.card)
  have v : 4+(x : ℝ) ≤ U*((4+x:ℕ):ℝ) := by
    norm_num
    nlinarith [sc.large,mul_le_mul_of_nonneg_right sc.large (Nat.cast_nonneg (α:=ℝ) x)]
  refine (add_le_add ((add_le_add le_rfl a).trans v) s).trans ?_
  rw [debit,← mul_add,← Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans sc.large)
  rw [Nat.cast_le]
  unfold x
  nlinarith [Nat.zero_le (n*Fintype.card V), Nat.zero_le (M*w.card), Nat.zero_le (n*M*w.card)]

end Online

end
end FastLDMI.DTree
