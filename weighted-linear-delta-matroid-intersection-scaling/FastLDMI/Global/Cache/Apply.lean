import FastLDMI.Global.Cache.Congruence

/-! # The packed complete table -/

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

def mul (b : MM.Bank) (A B : Sq K n) := do
  let C ← invoke (TimeSplit.run b A B)
  ref (Matrix.of C)

theorem mul_eq (h : g.menu.Good) (A B : Sq K n) :
    (mul g.menu A B).val = A * B ∧
    (mul g.menu A B).time = 1+TimeSplit.time g.menu K n n n +1+1 := by
  simp only [mul,bind_time,bind_val,invoke_val,invoke_time,ref_val,ref_time,TimeSplit.run_eq h]
  first | exact ⟨rfl,rfl⟩ | trivial

def applyBasis (g : Kernels) (Z A : Sq K n) := do
  let w ← ref g.wide
  let b ← ref g.menu
  let B ← negate A
  let I ← invoke (generalized w Z)
  let T ← Pulse.flip (slots n) (slots n) I
  let X ← mul b T B
  mul b X I


end
end FastLDMI.Global.Cache
