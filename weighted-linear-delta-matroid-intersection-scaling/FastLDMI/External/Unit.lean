import FastLDMI.External.Slab

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

def unit (c β n : ℕ) (C D : Finset V) := (c+1)*β*n*C.card*D.card

structure Rate (v : Axis V) (w : Axis W) (G : MM.Kernels) (K : Type) [Field K]
    (C D : Finset V) (n β : ℕ) : Prop where
  size : Size v w C D n
  fuel : Fuel G K n β

namespace Rate
variable (u : Rate v w G K C D n β)
include u

theorem beta (c : ℕ) : (c+1)*n*C.card*D.card ≤ unit c β n C D :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right (c+1) u.fuel.pos))))

theorem scale (c : ℕ) : β*n*C.card*D.card ≤ unit c β n C D :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))))

theorem data (c : ℕ) : n*C.card ≤ unit c β n C D := by
  apply le_trans _ (u.beta c)
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))).trans
    (Nat.le_mul_of_pos_right _ (card_pos.mpr u.size.active))

theorem wide (c : ℕ) : n ≤ unit c β n C D :=
  (Nat.le_mul_of_pos_right _ u.size.positive).trans (u.data c)

theorem pos (c : ℕ) : 1 ≤ unit c β n C D := u.size.nontrivial.trans (u.wide c)

theorem readout (c : ℕ) (A : Matrix V W K) :
    (display v w C A).time ≤ 1500 * unit c β n C D := by
  apply (display_le u.size _).trans
  rw [mul_assoc];exact Nat.mul_le_mul_left _ (u.data c)

theorem importRows (c : ℕ) (E : Matrix W V K) :
    (turn v w C E).time ≤ 1500 * unit c β n C D := by
  apply (turn_le u.size _).trans
  rw [mul_assoc];exact Nat.mul_le_mul_left _ (u.data c)
end Rate


end
end FastLDMI.External
