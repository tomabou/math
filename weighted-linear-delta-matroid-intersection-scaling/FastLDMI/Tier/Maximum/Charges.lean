import FastLDMI.Tier.Maximum.Ticket

/-! # Pooling disjoint replies in an uncapped projection -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}



open Traverse Stream

theorem replies_bound {J : Stream.Jobs V K k} (j : Replies g K)
    (h : V) (u : 1 ≤ R) (a : k ≤ Fintype.card V) (M : ℕ) :
    (∑ i, DTree.price R M J k id g i (j i)) ≤
      R*(allowance M (Fintype.card V) (Fintype.card V)
        (portion volume J k id) (portion area J k id):ℝ) := by
  simp only [DTree.price,← Finset.mul_sum,← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans u)
  apply Nat.cast_le.mpr
  refine (reserve_split (M:=M) J k id j).trans ?_
  unfold allowance
  have l := potential_split g h
  apply Nat.add_le_add
  · exact Nat.mul_le_mul (by omega)
      (stipend_mono le_rfl (Nat.add_le_add_right (card_le_univ _) _))
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _)

theorem cost_capture {J : Stream.Jobs V K k} {n : ℕ} (j : Replies g K)
    (h : V) (u : 1 ≤ R) (a : k ≤ Fintype.card V) (M : ℕ)
    (s : (n:ℝ) ≤ R*((2*basic M (Fintype.card V):ℕ):ℝ) +
      ∑ i,DTree.price R M J k id g i (j i)) :
    (n:ℝ) ≤ R*((2*basic M (Fintype.card V)+allowance M (Fintype.card V)
      (Fintype.card V) (portion volume J k id) (portion area J k id):ℕ):ℝ) := by
  rw [Nat.cast_add,mul_add]
  exact s.trans (add_le_add le_rfl (replies_bound j h u a M))

end
end FastLDMI.Tier.Maximum
