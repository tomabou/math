import FastLDMI.DTree.Service

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

/-! # Uniform upper bound on the numerical charge of the picker -/

def factor (R : ℝ) (N : ℕ) := ⌈R⌉₊ * (Nat.log 2 N+1) * 300000000000

theorem payment {n N d M : ℕ} (R : ℝ) (q : n+1 ≤ N) (a : d ≤ M) (f : d ≤ N)
    (j x b : ℕ) :
    tariff R d n j x b ≤ factor R N * (N^2 + N*M*(j+x) + b) := by
  let L := Nat.log 2 N + 1
  let c := N^2 + N*M*(j+x) + b
  have p : 0 < L := Nat.succ_pos _
  have n₀ : n ≤ N := Nat.le_of_succ_le q
  have l : Nat.log 2 n + 1 ≤ L := Nat.succ_le_succ (Nat.log_mono_right n₀)
  have t : potential n + n + 1 ≤ 3*L*N := by
    have y : potential n ≤ 2*L*N := Nat.mul_le_mul (Nat.mul_le_mul_left 2 l) n₀
    have s : n+1 ≤ L*N := q.trans (Nat.le_mul_of_pos_left _ p)
    nlinarith
  have u : stipend d n (j+x) ≤ 30000000000*(2*N+M*(j+x)) := by
    apply Nat.mul_le_mul_left
    rw [Nat.mul_succ]; have := Nat.mul_le_mul_right (j+x) a
    omega
  have v : (potential n+n+1)*stipend d n (j+x) ≤ 180000000000*L*c := by
    refine (Nat.mul_le_mul t u).trans ?_
    unfold c
    rw [mul_add _ _ b]
    refine le_trans ?_ (Nat.le_add_right _ _)
    ring_nf
    omega
  have w : (n*n+b)*2000 + 4000000000*(n+1)^2 ≤ 5000000000*L*c := by
    have y := Nat.pow_le_pow_left q 2
    have y' : n*n ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul n₀ n₀
    rw [Nat.mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ p))
    unfold c
    omega
  rw [tariff,factor,Nat.mul_assoc,Nat.mul_assoc]
  rw [← Nat.mul_assoc _ 300000000000]
  apply Nat.mul_le_mul_left
  change _ ≤ L * 300000000000 * c
  unfold allowance
  rw [add_assoc]
  refine (Nat.add_le_add v w).trans ?_
  ring_nf
  omega

end Root

end
end FastLDMI.DTree
