import FastLDMI.Blocking.Pipe.Tier.EmitBound

/-! The emitted directions account exactly for the part removed by the quotient. -/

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

variable {mask₀ : Flags k} {is : List (Fin k)} {xs ys : List (Spot N k K)} {x₀ : Spot N k K}

theorem emit_sum (r : MM.Schur.ValidReport (H*slice B m) R)
    (d : is.Nodup) (v y : Fin k → K) :
    expansion (emit N m (H*slice B m) (R.1*H) R.2.1.2 is).value v y =
      ∑ p ∈ is.toFinset, (v ⬝ᵥ (H*slice B m).col p) * ((R.1*H) p ⬝ᵥ y) := by
  induction is with
  | nil => simp [expansion,emit]
  | cons p is ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    rw [List.toFinset_cons,Finset.sum_insert (by simpa)]
    simp only [emit]
    split
    · exact (List.sum_cons).trans (congrArg (_+·) (ih b))
    next t =>
      rw [ih b]
      apply Eq.symm
      apply add_eq_right.mpr
      by_cases h : N ≤ m+p.val
      · rw [spills r h,dotProduct_zero,zero_mul]
      have o : R.2.1.2 p = false := Bool.eq_false_iff.mpr (fun e => t ⟨lt_of_not_ge h,e⟩)
      rw [show (R.1*H) p = 0 from funext (omitted r o),zero_dotProduct,mul_zero]

def chosen (B : Rect K k N) (H : Sq K k) (m : ℕ) (R : MM.Schur.Report K k k) :=
  (emit N m (H*slice B m) (R.1*H) R.2.1.2 (List.finRange k)).value

theorem account (r : MM.Schur.ValidReport (H*slice B m) R) (v y : Fin k → K) :
    expansion (chosen B H m R) v y + v ⬝ᵥ peel H (H*slice B m) R.1 *ᵥ y =
      v ⬝ᵥ H *ᵥ y := by
  rw [peel,sub_mulVec,dotProduct_sub]
  have e : expansion (chosen B H m R) v y =
      v ⬝ᵥ ((H*slice B m)*(R.1*H)) *ᵥ y := by
    rw [chosen,emit_sum r (List.nodup_finRange k),show (List.finRange k).toFinset = univ by ext;simp,
      ←mulVec_mulVec,dotProduct_mulVec]
    rfl
  rw [e,add_sub_cancel]


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
