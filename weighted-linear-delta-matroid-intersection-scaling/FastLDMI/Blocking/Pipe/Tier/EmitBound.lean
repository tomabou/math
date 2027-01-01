import FastLDMI.Blocking.Pipe.Tier.Emit

/-! Charge a distinct selected direction to a column pivot. -/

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

theorem short (r : MM.Schur.ValidReport E R) (d : is.Nodup) :
    (emit N m E D R.2.1.2 is).value.length ≤ E.rank := by
  have e := r.inv.transpose.leading_rank le_rfl
  rw [←Matrix.transpose_mul] at e
  change Eᵀ.rank = (MM.Schur.marks (MM.Schur.diagonalBits (R.1*E)) le_rfl).card at e
  rw [Matrix.rank_transpose,←r.colFlags] at e
  let f := fun i : Fin k => m+i.val
  let w := emit N m E D R.2.1.2 is
  have t : ((w.value.map Spot.pos).map Fin.val).toFinset ⊆
      (MM.Schur.marks R.2.1.2 le_rfl).image f := by
    intro y u
    obtain ⟨j,a,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp u)
    obtain ⟨x,b,rfl⟩ := List.mem_map.mp a
    obtain ⟨p,_,_,v,rfl⟩ := emitted b
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,v⟩,rfl⟩
  have h := (card_le_card t).trans card_image_le
  rw [List.toFinset_card_of_nodup ((distinct d).map Fin.val_injective),
    List.length_map,List.length_map,←e] at h
  exact h

theorem omitted (r : MM.Schur.ValidReport E R) (h : R.2.1.2 p = false) :
    ∀ j, (R.1*H) p j = 0 := by
  rw [r.colFlags] at h
  have e := r.inv.cols.omitted (i:=p) (by rw [←Matrix.transpose_mul];exact h)
  exact MM.Schur.zero_row_mul (A:=R.1) (i:=p) e H

theorem spills (r : MM.Schur.ValidReport (H*slice B m) R) (h : N ≤ m+p.val) :
    (H*slice B m).col p = 0 := by
  rw [column,off_slice h,mulVec_zero]


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
