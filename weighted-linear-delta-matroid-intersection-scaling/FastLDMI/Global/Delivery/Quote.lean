import FastLDMI.Global.Delivery.Direct

/-! # Per-level budget for the interval recursion -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}
variable [DecidableEq K] {g : Tag} {H : List Tag} {Z : Matrix V W K}
    (cfg : Config T K v w M m β γ R S) (ok : Suitable M R γ S l)
    (target : Common l C) (pivot : t ∈ l) (cols : n = C.card) (nz : 0 < n)
    (small : n ≤ a)
variable {Y : Finset V} {X : Matrix V W K}

def load (S : Finset ℕ) (M a : ℕ) (l : Pack V K) := M^2*mass l + stock S M a l

def tax (β γ R : ℕ) := bundle β γ R + 300*γ + 1000

def price (β γ R : ℕ) (S : Finset ℕ) (M a m n d : ℕ) (l : Pack V K) :=
  tax β γ R * (m*n + 10*(d+1)*load S M a l)

def inner (β γ R : ℕ) (S : Finset ℕ) (M a d : ℕ) (l : Pack V K) :=
  tax β γ R * ((4+10*d)*load S M a l)

def last (β γ R : ℕ) (S : Finset ℕ) (M a m n : ℕ) (l : Pack V K) :=
  20+(4+M^2*24)+bundle β γ R*(plain M m n (mass l)+stock S M a l)

theorem merged (S : Finset ℕ) (M a : ℕ) (l r₀ : Pack V K) :
    load S M a l + load S M a r₀ ≤ load S M a (l++r₀) := by
  unfold load
  rw [mass_add,mul_add,add_add_add_comm]
  exact Nat.add_le_add_left ((Pressure.plan Stage.test S).merge ..) _

theorem low_load (h : 0 < M) (S : Finset ℕ) (a : ℕ) (l : Pack V K) :
    mass l ≤ load S M a l := by
  refine le_trans ?_ (Nat.le_add_right ..)
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem base_load (p : 0 < l.length) (S : Finset ℕ) (M a : ℕ) :
    M^2 ≤ load S M a l := by
  exact (Nat.le_mul_of_pos_right _ (p.trans_le (mass_len l))).trans (Nat.le_add_right ..)

theorem one_load (h : 0 < M) (p : 0 < l.length) (S : Finset ℕ) (a : ℕ) :
    1 ≤ load S M a l := p.trans_le ((mass_len l).trans (low_load h S a l))

theorem cheap_tax : 1000 ≤ tax β γ R := Nat.le_add_left .. 

theorem inner_leaf (h : 0 < M) (s : Stage V K) :
    2 + 300*γ*M^2*mass [s] ≤ inner β γ R S M a d [s] := by
  have z := one_load h (show 0 < [s].length by simp) S a
  have t : M^2*mass [s] ≤ load S M a [s] := Nat.le_add_right ..
  have b : 300*γ + 2 ≤ tax β γ R := by unfold tax; omega
  rw [mul_assoc (300*γ)]
  apply le_trans (b:= (300*γ+2)*load S M a [s])
  · rw [add_mul,add_comm (300*γ*_) (2*_)]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ t)
  exact Nat.mul_le_mul b (Nat.le_mul_of_pos_left _ (by omega))

end
end FastLDMI.Global.Delivery
