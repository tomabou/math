import FastLDMI.Blocking.Pipe.Tier.BatchBill

/-! Settlement with half the room reserved for the next epoch. -/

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

theorem lease_spec (a : Permit θ N q C) (l : Mosaic.Layout n ℓ N)
    (h : (x.pending j').length ≤ 2*n) (g : n*n ≤ L + N*q*(2*z+1)) :
    (∀ u v, l.block u = l.block v →
      cell l (lease l θ z x j').value u v = cell l x u v) ∧
    (∀ i, ((lease l θ z x j').value.pending i).length ≤ (x.pending i).length) ∧
    ((lease l θ z x j').value.pending j').length ≤ z ∧
    (lease l θ z x j').cost + capital (2*C) N q (lease l θ z x j').value ≤
      capital (2*C) N q x + 2000*C*L + 16*n+40 := by
  have u := length_time (x.pending j')
  simp only [lease,length_value]
  split
  · rename_i t
    refine ⟨fun _ _ d => drain_value a l h d,?_,by simp [drain_length],?_⟩
    · intro i
      rw [drain_length]
      split <;> omega
    have y := Nat.mul_le_mul_left (N*q) (show 2*z+1 ≤ z+(x.pending j').length by omega)
    rw [mul_add (N*q) z] at y
    have b := drain_time (L:=L+N*q*(x.pending j').length) a l h t (by omega)
    unfold capital
    rw [←drain_mass l θ x j',mul_add]
    ring_nf at b ⊢
    scalar_charges
  refine ⟨fun _ _ _ => rfl,fun _ => le_rfl,by simp only; omega,?_⟩
  scalar_charges


end Cash

end
end FastLDMI.Blocking.Tree.Tier
