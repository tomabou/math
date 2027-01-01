import FastLDMI.Blocking.Pipe.Tier.Space

/-! Committing one physical pivot followed by recovery of workspace. -/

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

def pay (θ : MM.Kernels) (q : ℕ) (u : Physical N K) (U : Finset (Fin N)) :=
  let x := Tree.flip θ q u U
  let y := free θ q x.value.1
  Result.mk (y.value,x.value.2) (callWith 4+x.cost+fields 2+callWith 3+y.cost+produce 2)

theorem paid (a : Permit θ N q C) (z : Arrayed u A p q)
    (x : Alt A) (h : Reg A U) (l : Below p U) (n : U.Nonempty) :
    Flipped A U p q u (pay θ q u U).value.1 (pay θ q u U).value.2 ∧
    (pay θ q u U).value.1.table.pending.length ≤ q/2 ∧
    (pay θ q u U).cost + 2*potential C q (pay θ q u U).value.1 ≤
      2*potential C q u + 6500*C*(N*q*U.card) := by
  have w := flip_valid a z x h l n
  obtain ⟨e,r,t,f⟩ := free_room a w.array.room
  simp only [pay]
  refine ⟨⟨z,⟨?_,by omega,?_⟩,t.trans w.keep,w.size,w.valid,w.alt,w.pivot⟩,r,?_⟩
  · intro i m j
    rw [t]
    exact w.array.originals i m j
  · unfold Physical.Represents
    rw [e,t]
    exact w.array.rep
  have d := flip_price a z n
  have i := (Nat.le_mul_of_pos_right N a.root_pos).trans
    ((Nat.le_mul_of_pos_right _ (card_pos.mpr n)).trans (Nat.le_mul_of_pos_left _ a.charge))
  have y := a.positive
  rw [show 6500*C*(N*q*U.card) = 2*(3100*C*(N*q*U.card)) + 300*(C*(N*q*U.card)) by ring]
  scalar_charges


end Cash

end
end FastLDMI.Blocking.Tree.Tier
