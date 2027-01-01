import FastLDMI.Tier.Service.Run

/-! # A common cost unit for opening, principal pivots, odd solves and replay -/

open Finset
namespace FastLDMI.Tier.Service
open Numeric Numeric.Dispatch Numeric.Dynamic Scaling
noncomputable section

variable {m k H M N u s a b j d l h e c f g y W D R : ℕ}
    {policy : Traverse.Policy} {mode : Adapt.Mode} {tax : Tariff}
    {B C ε : ℝ}

structure Currency (B C ε : ℝ) (N c : ℕ) : Prop where
  positive : 0 < c
  sweep : ∀ n ≤ N, Sweep.charge C ε n + 2048 ≤ c
  pivot : TimeSplit.factor (MM.Schur.factor B C ε) ε N ≤ c
  odd : Odd.service B C ε N ≤ c
  normalize : (bits N+1)*(1000+4*TimeSplit.fee C ε N) ≤ c

def Payment (tax : Tariff) (c N M : ℕ) :=
   ∀ j a b, tax j a b ≤ c * (N^2 + N*M*(j+a) + b)

structure Fits (N m M H u s h : ℕ) (mode : Adapt.Mode) : Prop where
  wide : 12*m+1 ≤ N
  pos : 0 < M
  cover : N ≤ M^2
  maximum : u ≤ M
  replay : 0 < s
  clock : s ≤ h
  dense : mode = .dense → u ≤ h
  short : mode = .short → H^2 ≤ 32*N

/-- `units` is an upper bound on a sum of arithmetic costs. It is never
charged by the algorithm. The columns and the area are the exact amounts
removed from the nested packet account. -/
def units (c N M h r b : ℕ) := c*(N^2*h+N*M*r+b)

theorem Fits.npos (z : Fits N m M H u s h mode) : 0 < N := by have := z.wide; omega
theorem Fits.time (z : Fits N m M H u s h mode) : 0 < h := z.replay.trans_le z.clock

variable (x : Currency B C ε N c) (z : Fits N m M H u s h mode)
include x z

theorem square (r b : ℕ) : N^2 ≤ units c N M h r b := by
  exact (Nat.le_mul_of_pos_right _ z.time).trans (((Nat.le_add_right _ _).trans
    (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_left _ x.positive))

theorem one (r b : ℕ) : 1 ≤ units c N M h r b :=
  (Nat.pow_le_pow_left (show 1 ≤ N from z.npos) 2).trans (square x z r b)

theorem columns (r b : ℕ) : N*r ≤ units c N M h r b := by
  calc
    _ ≤ N*M*r := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ z.pos)
    _ ≤ _ := ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_left _ x.positive)

theorem area (r b : ℕ) : b ≤ units c N M h r b :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ x.positive)

omit x in
theorem smaller (w : k ≤ m) :
    m+1 ≤ N ∧ k+1 ≤ N ∧ Stream.GridSize m k + 1 ≤ N ∧
      Material.scale (Stream.GridSize m k) ≤ N := by
  have := z.wide
  unfold Material.scale Stream.GridSize
  omega


end
end FastLDMI.Tier.Service
