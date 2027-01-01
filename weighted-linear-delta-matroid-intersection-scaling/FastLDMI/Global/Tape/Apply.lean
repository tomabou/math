import FastLDMI.Global.Tape.Synchronize

/-! # Two-sided delivery to a full table with a sparse active set -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Tape
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Delivery Pulse
noncomputable section

variable {V U W K A B : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [DecidableEq K]
    {v : Axis V} {e : Axis U} {w : Axis W} {s t : Stage U K}
    {l r z : Pack U K} {S : Finset ℕ} {M m a c d β γ R n i : ℕ}
    {T : MM.Seed} {H : List Tag}
variable {Y : Finset U} {x y j : U} {D : List U}
    {X Z Z' J : Matrix U U K}

def fee (β γ R d : ℕ) := 300*(tax β γ R+1)*(d+1)

def invoice (β γ R : ℕ) (S : Finset ℕ) (M a d : ℕ) (l : Pack U K) :=
  fee β γ R d * (M^2*(1+a)+stock S M a l)

def localTime (n b : ℕ) := 3+n*27+1+(4+n*(4+(3+b*19)+4)+1+1)

theorem sync_cost (q : e.len ≤ M^2) (c : Y.card ≤ a) :
    localTime e.len Y.card ≤ 50*(M^2*(1+a)+1) := by
  have t := Nat.mul_le_mul q c
  unfold localTime
  nlinarith only [q,t,Nat.zero_le (M^2*a)]

theorem cost (h : 0 < M) (q : e.len ≤ M^2) (c : Y.card ≤ a) (w : mass l ≤ a) :
    let p := price β γ R S M a (M^2) Y.card d l+16
    let b := localTime e.len Y.card
    16+1+(p+1+(b+1+(p+1+(b+1+4)))) ≤ invoice β γ R S M a d l := by
  let D := M^2*(1+a)+stock S M a l
  have j : 1 ≤ D := Nat.add_pos_left (Nat.mul_pos (Nat.one_le_pow 2 _ h) (by omega)) _
  have r : D ≤ (d+1)*D := Nat.le_mul_of_pos_left _ (by omega)
  have p : price β γ R S M a (M^2) Y.card d l ≤ 11*tax β γ R*(d+1)*D := by
    have v : M^2*Y.card ≤ D :=
      (Nat.mul_le_mul_left _ (c.trans (Nat.le_add_left ..))).trans (Nat.le_add_right ..)
    have b : load S M a l ≤ D :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (w.trans (Nat.le_add_left ..))) _
    have t := Nat.mul_le_mul_left (10*(d+1)) b
    unfold price
    rw [mul_comm 11,mul_assoc (tax ..),mul_assoc (tax ..)]
    simp only [mul_assoc 10,mul_assoc 11] at t ⊢
    exact Nat.mul_le_mul_left _ (by omega)
  have z := sync_cost q c
  have t : M^2*(1+a)+1 ≤ 2*D := by unfold D at j ⊢; omega
  change _ ≤ 300*(tax β γ R+1)*(d+1)*D
  have : 1 ≤ tax β γ R := le_trans (by decide) cheap_tax
  have k := Nat.mul_le_mul_right ((d+1)*D) this
  simp only [mul_assoc] at p ⊢
  rw [add_mul (tax ..),one_mul]
  rw [one_mul] at k
  omega

def move (T : MM.Seed) (e : Axis U) (M d : ℕ) (H : List Tag)
    (Y : Finset U) (l : Pack U K) (X Z : Matrix U U K) := do
  let m ← External.sq M
  let A ← applyBlock T e e M m d H l Y X
  let B ← sync e Y A Z
  let C ← applyBlock T e e M m d H l Y B
  let D ← sync e Y C A
  Pulse.join D C

end
end FastLDMI.Global.Tape
