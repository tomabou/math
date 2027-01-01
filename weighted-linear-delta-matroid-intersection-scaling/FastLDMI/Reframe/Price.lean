import FastLDMI.Reframe.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Reframe
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}
open Peel Crossing
variable {J : Finset (Fin k)} {a b : Fin k} {U : Finset V} {v : Axis V}
variable {N₀ : ℕ → Matrix V V K} {π : ℕ → V → ℤ} {g : Fin k → Action V K}
  {X : Store V K}
open Fold
local notation "ticket" => (Fold.labels s g π)
local notation "entries" => (Fold.expose v (Response.began w Q) s g (sheet s g π N₀ Q))
open Pulse
variable [DecidableEq K] {ε S Y b₁ c₁ : ℝ} {β R M H u p d : ℕ} {T : MM.Kernels}
open Conjugate
variable {x : Store V K}


structure Costed (n H M β R : ℕ) (B C ε : ℝ) : Prop where
  size : n+1 ≤ H
  dim : H ≤ M^2
  positive : 1 ≤ β
  bits : 1 ≤ R
  odd : Odd.service B C ε H ≤ β
  schur : TimeSplit.factor (MM.Schur.factor B C ε) ε H ≤ β

def allowance (β R M p : ℕ) := β*R^3*M^2*(M^2+M*p)

namespace Costed
variable (z : Costed n H M β R b₁ c₁ ε)
include z

theorem basic (p : ℕ) :
    (n+1)^2 ≤ allowance β R M p ∧ n*(R*M)^2 ≤ allowance β R M p ∧
    β*R^3*M^2*M^2 ≤ allowance β R M p := by
  have c := z.size.trans z.dim
  have x : 1 ≤ β*R^3 := Nat.one_le_iff_ne_zero.mpr (by
    have := z.positive;have := z.bits;positivity)
  have w : β*R^3*M^2*M^2 ≤ allowance β R M p := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have l : R^2 ≤ β*R^3 := by
    have e : R^2 ≤ R^3 := pow_le_pow_right₀ z.bits (by decide)
    exact e.trans (Nat.le_mul_of_pos_left _ z.positive)
  refine ⟨le_trans ?_ w,le_trans ?_ w,w⟩
  · rw [sq]
    exact Nat.mul_le_mul (c.trans (Nat.le_mul_of_pos_left _ x)) c
  · rw [show n*(R*M)^2 = R^2*n*M^2 by ring]
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul l (Nat.le_of_succ_le c)

theorem extra (p u : ℕ) :
    Odd.service b₁ c₁ ε H * H * (n+1+2*M*p) ≤ 2*allowance β R M p ∧
    Forward.pivotCost b₁ c₁ ε H n p M u .short ≤ allowance β R M p := by
  have g := z.size.trans z.dim
  have d : β ≤ β*R^3 := Nat.le_mul_of_pos_right _ (pow_pos z.bits _)
  constructor
  · unfold allowance
    rw [mul_left_comm 2,show 2*(M^2+M*p)=2*M^2+2*M*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (z.odd.trans d) z.dim) (by omega)
  · exact Nat.mul_le_mul (Nat.mul_le_mul (z.schur.trans d) g)
      (Nat.add_le_add_right g _)

end Costed

end
end FastLDMI.Reframe
