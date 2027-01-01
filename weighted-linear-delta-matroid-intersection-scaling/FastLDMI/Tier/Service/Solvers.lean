import FastLDMI.Tier.Service.Opening

/-! # One tariff for both support-sensitive and dense pivoting modes -/

open Finset
namespace FastLDMI.Tier.Service
open Numeric Numeric.Dispatch Numeric.Dynamic Scaling
noncomputable section

variable {m k H M N u s a b j d l h e c f g y W D R : ℕ}
    {policy : Traverse.Policy} {mode : Adapt.Mode} {tax : Tariff}
    {B C ε : ℝ}

variable (x : Currency B C ε N c) (z : Fits N m M H u s h mode)
include x z

theorem inversion (w : k ≤ m) (g : d ≤ R) (b : ℕ) :
    Trial.pivotCost B C ε N m k d M u mode ≤ 225 * units c N M h R b := by
  have q := (smaller z w).2.2.1
  have f := x.pivot
  have v : Forward.extra (Stream.GridSize m k) d M u mode ≤ N*h+M*R := by
    cases mode
    · exact Nat.add_le_add (q.trans (Nat.le_mul_of_pos_right _ z.time)) (Nat.mul_le_mul_left _ g)
    exact (Nat.mul_le_mul q (z.dense rfl)).trans (Nat.le_add_right _ _)
  have a : Forward.pivotCost B C ε N (Stream.GridSize m k) d M u mode ≤
      units c N M h R b := by
    calc
      _ ≤ c*N*(N*h+M*R) := Nat.mul_le_mul (Nat.mul_le_mul f q) v
      _ ≤ _ := by unfold units; ring_nf; omega
  have t := (square_fee x z w R b).1
  unfold Trial.pivotCost
  omega

theorem odd (w : k ≤ m) (g : d ≤ R) (b : ℕ) :
    Trial.cost B C ε N m k d u M mode ≤ 450 * units c N M h R b := by
  have q := (smaller z w).2.1
  have f := x.odd
  have p := z.time
  have v : Trial.requests B C ε N k d u M mode ≤ 2 * units c N M h R b := by
    cases mode
    · have a : k+1+2*M*d ≤ N*h+2*M*R :=
        Nat.add_le_add (q.trans (Nat.le_mul_of_pos_right _ p)) (Nat.mul_le_mul_left _ g)
      calc
        _ ≤ c*N*(N*h+2*M*R) := Nat.mul_le_mul (Nat.mul_le_mul_right _ f) a
        _ ≤ _ := by unfold units; ring_nf; omega
    have a : (k+1+d)*u ≤ N*h+M*R := by
      rw [Nat.add_mul,Nat.mul_comm M]
      exact Nat.add_le_add (Nat.mul_le_mul q (z.dense rfl)) (Nat.mul_le_mul g z.maximum)
    calc
      _ ≤ c*N*(N*h+M*R) := Nat.mul_le_mul (Nat.mul_le_mul_right _ f) a
      _ ≤ _ := by unfold units; ring_nf; omega
  have t := (square_fee x z w R b).1
  unfold Trial.cost
  omega

theorem adaptive (w : k ≤ m) (R b : ℕ) :
    Adapt.cost C ε N k m H u mode ≤ 920 * units c N M h R b := by
  have q := (smaller z w).2.1
  have p : m ≤ N := (Nat.le_succ _).trans (smaller z w).1
  have g := one x z R b
  cases mode
  · have l : 512*N*(k+1) ≤ 512*units c N M h R b := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      apply (Nat.mul_le_mul_left _ q).trans
      rw [← pow_two]
      exact square x z R b
    have j : 12*m*H^2 ≤ 384 * units c N M h R b := by
      calc
        _ ≤ 12*N*(32*N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ p) (z.short rfl)
        _ = 384*N^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (square x z R b)
    rw [Adapt.cost]
    omega
  have a := x.normalize
  have v : (bits N+1)*Adapt.rate C ε N u*max 1 k ≤ units c N M h R b := by
    rw [Adapt.rate,← Nat.mul_assoc,← Nat.mul_assoc]
    have t : max 1 k ≤ N := by omega
    calc
      _ ≤ c*N*h*N := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ a) (z.dense rfl)) t
      _ ≤ _ := by unfold units; ring_nf; omega
  rw [Adapt.cost]
  omega


end
end FastLDMI.Tier.Service
