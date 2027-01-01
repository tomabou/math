import FastLDMI.DTree.Admission.Price

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open MM Tier Tier.Service Tier.Traverse Scaling Arms.Dag
namespace Admission

variable {g₀ : MM.Kernels} {ε S T' C D : ℝ} {n m N M u γ : ℕ} {policy : Policy}

/-! # Sparse payment, dense fixed charge and decision work -/

def sparseTax (C D ε : ℝ) (N M m : ℕ) := Root.tariff (reserve C D ε N) M m
def denseTax (C D ε : ℝ) (N u m : ℕ) :=
  Root.tariff (Rapid.boosted (6*(m+1)) (↑(reserve C D ε N*u))) 0 m

theorem sparse_price : Root.factor (reserve C D ε N) N ≤ price C D ε N := by
  apply le_trans _ (Nat.le_add_right _ _)
  unfold Root.factor
  rw [Nat.ceil_natCast,← Nat.log2_eq_log_two]
  have q : bits N ≤ (bits N)^2 := by nlinarith
  change reserve C D ε N * bits N * 300000000000 ≤ _
  rw [mul_comm _ 300000000000,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) q

theorem dense_price (s : Size m N M u) :
    Root.factor (Rapid.boosted (6*(m+1)) (↑(reserve C D ε N*u))) N ≤ price C D ε N*u := by
  have a : Nat.log 2 (6*(m+1))+1 ≤ bits N := by
    rw [bits,Nat.log2_eq_log_two]
    exact Nat.succ_le_succ (Nat.log_mono_right (Nat.le_of_succ_le (small s).1))
  unfold Root.factor Rapid.boosted
  rw [← Nat.cast_mul,Nat.ceil_natCast,← Nat.log2_eq_log_two (n:=N)]
  change reserve C D ε N*u * (1000*(Nat.log 2 (6*(m+1))+1)) * bits N * 300000000000 ≤ _
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left 1000 a)))) _
  ring_nf
  omega

theorem sparse_paid (s : Size m N M u) (v : price C D ε N ≤ γ) :
    Service.Payment (sparseTax C D ε N M m) γ N M := by
  intro j a b
  exact (Root.payment _ (small s).2.2 le_rfl (small s).2.1 j a b).trans
    (Nat.mul_le_mul_right _ (sparse_price.trans v))

theorem dense_paid (s : Size m N M u) (v : price C D ε N ≤ γ) :
    Panel.Fixed (denseTax C D ε N u m) γ N u := by
  intro j
  have h := Root.payment (Rapid.boosted (6*(m+1)) (↑(reserve C D ε N*u)))
    (small s).2.2 (le_refl 0) (Nat.zero_le _) j 0 0
  rw [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.add_zero] at h
  rw [Nat.mul_right_comm γ]
  exact h.trans (Nat.mul_le_mul_right _ ((dense_price s).trans (Nat.mul_le_mul_right u v)))

theorem probe_paid (s : Size m N M u) (v : price C D ε N ≤ γ) :
    3000000001*(m+1)^2+10 ≤ γ*N^2 := by
  have e : 400000000000000 ≤ γ := trial.trans v
  apply le_trans _ (Nat.mul_le_mul e (Nat.pow_le_pow_left (small s).2.2 2))
  nlinarith only [Nat.zero_le m,Nat.zero_le (m^2)]

end Admission

end
end FastLDMI.DTree
