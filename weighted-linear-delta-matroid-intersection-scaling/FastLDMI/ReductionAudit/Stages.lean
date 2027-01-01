import FastLDMI.ReductionAudit.Middle
import FastLDMI.ReductionAudit.Outer

/-! # One polynomial bound for all four compilation stages -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}
variable [Field K] [DecidableEq K] {m : Scale K ℚ}
variable {a b c i j k : ℕ} {x : A} {f : A → B} {g : B → C}
open LDMI.Prog

open Reduction Reduction.Physical
variable {n x y : ℕ}
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

def ceiling (N W : ℕ) := 1 + 421 * N * (W+1)

theorem capacities (n x y W : ℕ) :
    let L := ceiling (inputSize n x y) W
    W+W ≤ L ∧ 1 + labels n x y * (W+W) ≤ L ∧ dim n x y ≤ L := by
  dsimp only [ceiling]
  have q := dim_bound n x y
  have p : 2 ≤ 421 * inputSize n x y := by unfold inputSize; omega
  have k : 2 * labels n x y ≤ 421 * inputSize n x y := by unfold dim at q; omega
  have b := Nat.mul_le_mul_right W k
  have c := Nat.mul_le_mul_right W p
  rw [Nat.mul_succ]
  rw [Nat.mul_assoc,two_mul] at b
  rw [two_mul] at c
  rw [Nat.mul_add]
  omega

theorem stages {J : IntegerInput n x y K} (h : IsSkew J) :
    let L := ceiling (inputSize n x y) (maxWeight J)
    let w := shape K n x y
    Safe L (front K n x y) (asRat J) ∧ OK L w.prepare (1,problem J) ∧
    (∀ u, OK L w.finish u) ∧
    (∀ s, Safe L (back K n x y) (Skew.augment (asRat J),s)) := by
  obtain ⟨b,f,t⟩ := capacities n x y (maxWeight J)
  obtain ⟨p,q⟩ := outer (J := J) ((Nat.le_add_right _ _).trans b)
  obtain ⟨r,s⟩ := middle (valid h) b f t
  exact ⟨p,r,s,q⟩

end FastLDMI.ReductionAudit
