import FastLDMI.Tier.Maximum.Solve

/-! # A common payment for fixed-table search and realization -/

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



open DTree.Admission Scaling

structure Budget (g₀ : Kernels) (ε S T' C D : ℝ) (n N M u γ : ℕ) : Prop where
  size : Service.Size n N M u
  real : MM.Realizes g₀ ε S T' C D
  search : rate T' C D ε N ≤ γ
  project : Admission.price C D ε N ≤ γ

theorem reserve_le (N : ℕ) :
    Admission.reserve C D ε N ≤ Admission.price C D ε N := by
  unfold Admission.price
  have v := bits_pos N
  exact ((Nat.le_mul_of_pos_left _ (by decide : 0 < 400000000000000)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos v 2))).trans (Nat.le_add_right ..)

variable (b : Budget g₀ ε S T' C D n N M d γ)

include b

theorem pos : 0 < γ := by
  have := Admission.trial.trans b.project
  omega

theorem small : n+1 ≤ N := by have := b.size.large; omega

theorem stage :
    Admission.reserve C D ε N * (3*basic M n) ≤ 6000000*γ*N^2*M := by
  have x : M+1 ≤ 2*M := by have := b.size.high; omega
  refine le_trans (Nat.mul_le_mul ((reserve_le _).trans b.project)
    (Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul_left 1000000 x)
      (Nat.pow_le_pow_left (small b) 2)))) (le_of_eq ?_)
  ring

theorem calls :
    Admission.reserve C D ε N * allowance M n n 0 0 ≤ 2*γ*N^2*M := by
  have e := Admission.sparse_paid b.size b.project n 0 0
  rw [Admission.sparseTax,DTree.Root.tariff,Nat.ceil_natCast,Nat.add_zero,Nat.add_zero] at e
  refine le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) (e.trans ?_)
  have g : 1 ≤ M := by have := b.size.high; omega
  have t : N^2 ≤ N^2*M := Nat.le_mul_of_pos_right _ g
  have s : N*M*n ≤ N^2*M :=
    (Nat.mul_le_mul_left _ (Nat.le_of_succ_le (small b))).trans_eq (by ring)
  exact (Nat.mul_le_mul_left _ (show N^2 + N*M*n ≤ 2*(N^2*M) by omega)).trans_eq (by ring)

theorem exchange_paid {cost a e : ℕ} (a₀ : a ≤ 0) (e₀ : e = 0)
    (v : (cost:ℝ) ≤ Admission.reserve C D ε N*
        ((3*basic M n + allowance M n n a e : ℕ):ℝ)) :
    cost ≤ 6000002*γ*N^2*M := by
  rw [Nat.eq_zero_of_le_zero a₀,e₀,← Nat.cast_mul,Nat.cast_le] at v
  rw [Nat.mul_add] at v
  exact (v.trans (Nat.add_le_add (stage b) (calls b))).trans_eq (by ring)

end
end FastLDMI.Tier.Maximum
