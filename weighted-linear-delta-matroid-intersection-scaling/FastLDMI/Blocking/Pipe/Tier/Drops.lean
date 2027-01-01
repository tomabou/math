import FastLDMI.Blocking.Pipe.Tier.Publish

/-! Projecting a chunk out of the current quotient reduces the dimension by its rank. -/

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


namespace Sweep
open Matrix
variable {B : Rect K k N} {A : Rect K N k} {H D G E : Sq K k}
  {i j : Fin N} {p : Fin k} {v : Fin k → K}
  {R : MM.Schur.Report K k k}

def peel (H E G : Sq K k) := H - E * (G*H)

theorem drop (x : MM.Schur.Profile (H*D) G) :
    (H*D).rank + (peel H (H*D) G).rank ≤ H.rank := by
  let J := peel H (H*D) G
  let X := LinearMap.range (H*D).mulVecLin
  let Y := LinearMap.range J.mulVecLin
  have l : X ≤ LinearMap.range H.mulVecLin := by
    dsimp only [X];rw [mulVecLin_mul];exact LinearMap.range_comp_le_range _ _
  have m : Y ≤ LinearMap.range H.mulVecLin := by
    have e : J = H*(1-D*(G*H)) := by
      simp [J,peel,Matrix.mul_sub,Matrix.mul_assoc]
    unfold Y
    rw [e,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have u : H*D*G*J = 0 := by
    rw [show J = H - H*D*(G*H) by rfl,Matrix.mul_sub,
      ←Matrix.mul_assoc _ (H*D) (G*H),x.original,Matrix.mul_assoc,sub_self]
  have d : Disjoint X Y := by
    apply Submodule.disjoint_def.mpr
    rintro y ⟨v,h⟩ ⟨w,t⟩
    change (H*D) *ᵥ v = y at h
    change J *ᵥ w = y at t
    rw [←h,←x.original,←mulVec_mulVec,h,←t,mulVec_mulVec,u,zero_mulVec]
  have r := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [d.eq_bot,finrank_bot,Nat.add_zero] at r
  exact r.symm.le.trans (Submodule.finrank_mono (sup_le l m))


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
