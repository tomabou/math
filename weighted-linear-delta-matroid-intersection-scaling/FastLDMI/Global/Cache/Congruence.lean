import FastLDMI.Global.Cache.Basis

/-! # Computing the contragredient action using the fixed kernel family -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Cache
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {T I W V K : Type} [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq I] [DecidableEq V] [Field K] [DecidableEq K]
  {n k : ℕ} {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Unroll.Path P D s} {e : V ≃ Fin n} {d : Axis V}
  {A : Store V K} {L X : Matrix V V K} {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

def negate (A : Sq K n) :=
  fill (slots n) (slots n) fun i j => do
    let x ← cell A i j
    fneg x

theorem negate_val (A : Sq K n) : (negate A).val = -A := rfl

theorem negate_time (A : Sq K n) :
    (negate A).time ≤ 6+n*(8+n*14) := by
  refine (fill_time (slots n) (slots n) (n:=10) ?_).trans (by rw [slots_len])
  exact fun _ _ => le_rfl


theorem inverse {Z W : Sq K n} (s : IsUnit Z.det) (h : Profile Z W) :
    W = Z⁻¹ := by
  have q := congrArg (Z⁻¹ * ·) (sub_eq_zero.mp h.done)
  dsimp only at q
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ s,
    Matrix.one_mul] at q
  have t := congrArg (· * Z⁻¹) q.symm
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ s,Matrix.mul_one,Matrix.one_mul] using t

def fee (B C ε : ℝ) (N n u : ℕ) :=
  80*(n+1)^2 + Odd.elimRate B ε N u * (n+1)^2 +
    2*(TimeSplit.fee C ε N * N * ((n+n+1)*u))

theorem square_bound {b c t x y z : ℕ} (m : x ≤ 6+n*(8+n*14))
    (j : y ≤ 6+n*(8+n*11)) (p : z ≤ b) (q : t ≤ c) :
    1+1+(1+1+(x+1+(1+z+1+(y+1+(1+t+1+1+1+(1+t+1+1)))))) ≤
      80*(n+1)^2 + b + 2*c := by
  nlinarith only [m,j,p,q,Nat.zero_le n,Nat.zero_le (n^2)]

end
end FastLDMI.Global.Cache
