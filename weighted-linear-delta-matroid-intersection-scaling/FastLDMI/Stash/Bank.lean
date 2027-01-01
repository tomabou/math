import FastLDMI.Stash.Share

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Stash
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing
variable {X Y Z : List (Trace V)} {e : Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable [DecidableEq K] {G : Finset V}
variable {I : Finset V}


/-- A charge drawn from this step must suffice on any subset of
coordinates carried by the still pending shears. -/
def Affords (M a : ℕ) (D C G : Finset V) (x y : Store V K) (t : ℕ) :=
  ∀ I ⊆ G, (∑ i ∈ I, coin M D C y i) + I.card*(share M a * mute D G) ≤
    (∑ i ∈ I, coin M D C x i) + t

local notation "out" => (Grove.clean C P.mate x d 1)
variable (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
  (b₀ : Choice M a C x d G)
include z₀ w₀ b₀

theorem old_share (D : Finset V) (v : i ∈ G) :
    coin M D C x i ≤ coin M D C out i :=
  paid_full z₀ w₀ (b₀.root v).2 _ _

theorem pay_rest (D : Finset V) (l : I ⊆ G) :
    reserve M D C x + (∑ i ∈ I, coin M D C out i) ≤
      reserve M D C out + (∑ i ∈ I, coin M D C x i) + M^2*(C\G).card := by
  have k := l.trans b₀.1.1
  have p : ∑ i ∈ C\I, coin M D C x i ≤
      (∑ i ∈ C\I, coin M D C out i) + ∑ i ∈ C\I, if i ∈ G then 0 else M^2 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split
    next h => rw [add_zero];exact old_share z₀ w₀ b₀ _ h
    exact paid_any z₀ w₀ _ _ _
  have h : (C\I).filter (fun i => i ∉ G) = C\G := by
    ext i; simp only [mem_filter,mem_sdiff]; grind
  have v (i : V) : (if i ∈ G then 0 else M^2) = if i ∉ G then M^2 else 0 := by by_cases t : i ∈ G <;> simp [t]
  simp only [v,← sum_filter,h,sum_const,smul_eq_mul] at p
  have := sum_sdiff k (f:=coin M D C x)
  have := sum_sdiff k (f:=coin M D C out)
  rw [mul_comm]
  unfold reserve
  omega

theorem missed (r : j ∈ C) (s : j ∈ D) (l : I ⊆ G) :
    ((I.card * (share M a * mute D G) : ℕ) : ℤ) ≤
      (share M a:ℤ) * splitFee P.mate j C x out 1 := by
  have p := sum_le_sum (s:=I) (fun i v => Choice.missed z₀ w₀ b₀ r s i (l v))
  have q := p.trans (sum_le_sum_of_subset_of_nonneg (l.trans b₀.1.1)
    (fun i _ _ => Armed.dist_pos (Meter.shift_clean z₀ w₀) P.mate (mem_univ _) (mem_univ _)))
  simp only [sum_const,nsmul_eq_mul] at q
  rw [mul_left_comm,Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left q (Int.ofNat_nonneg _)


end
end FastLDMI.Stash
