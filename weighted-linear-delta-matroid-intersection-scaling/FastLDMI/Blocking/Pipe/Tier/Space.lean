import FastLDMI.Blocking.Pipe.Tier.Outlay

/-! A second shorter flush threshold for the physical table. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}



namespace Cash
open Mosaic Wall
open Physical (Stroke)
variable {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {p : ℕ} {x : Wall.Data ℓ N K}
    {f : Fin k → Fin N} {sheet : Sheet N} {pkt : Physical.Packet K N}

open Group
variable {u : Physical N K}

def free (θ : MM.Kernels) (q : ℕ) (u : Physical N K) :=
  let a := lengthRun u.table.pending
  let c := fields 3+callWith 1+a.cost+arith1+test1
  if q/2 < a.value then
    let r := flush θ u.table
    Result.mk ({u with table := r.value}) (c+callWith 2+r.cost+produce 2)
  else Result.mk u (c+produce 1)

theorem free_room (a : Permit θ N q C) (v : u.table.pending.length ≤ q) :
    Buffer.value (free θ q u).value.table = Buffer.value u.table ∧
    (free θ q u).value.table.pending.length ≤ q/2 ∧
    (free θ q u).value.coeff = u.coeff ∧
    (free θ q u).cost + 2*potential C q (free θ q u).value ≤ 2*potential C q u + 100*N := by
  have z := a.positive
  have t : q ≤ N := (Nat.le_mul_of_pos_left q a.root_pos).trans a.root.le
  have h : u.table.pending.length ≤ 2*N := by omega
  have y := length_time u.table.pending
  simp only [free,length_value]
  split
  · rename_i e
    refine ⟨flush_access a z h,by rw [flush_value a z h];simp,rfl,?_⟩
    have b : N*N ≤ N*q*u.table.pending.length+N*q*(q/2) := by
      rw [←mul_add, mul_assoc N q]
      exact Nat.mul_le_mul_left _ (a.root.ge.trans (Nat.mul_le_mul_left _ (by omega)))
    have d := deposit_cost a z le_rfl h e b
    simp only [potential,flush_value a z h,banked,List.length_nil,mul_zero] at d ⊢
    scalar_charges
  refine ⟨rfl,by simp only;omega,rfl,?_⟩
  scalar_charges


end Cash

end
end FastLDMI.Blocking.Tree.Tier
