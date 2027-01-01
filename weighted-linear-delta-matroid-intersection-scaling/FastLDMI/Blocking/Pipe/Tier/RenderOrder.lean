import FastLDMI.Blocking.Pipe.Tier.TabulateOrder

/-! The product agrees everywhere and the tag filter preserves every diagonal tile of each upper row. -/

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

theorem render_cost (v : Price θ K k q C) (l : xs.length ≤ k) (h : k ≤ N)
    (A : Rect K N k) (B : Rect K k N) :
    (render θ A B xs).cost ≤ 1100*C*(N*k*q) := by
  have b := times_price v l h A (fun i => ((pack xs).value i).dir)
  have a := times_price v l h Bᵀ (fun i => ((pack xs).value i).back)
  have c := pack_cost xs
  have y := (Nat.le_mul_of_pos_right (N*k) v.rate).trans (Nat.le_mul_of_pos_left _ v.fixed)
  have e := v.positive
  have d := Nat.le_mul_of_pos_right N e
  simp only [render,MM.tabulate_uniform,MM.loopCost,callWith,fields,
    sendArgs,produce,returnArgs,fetch1,pass1,store1,arith1,test1]
  ring_nf at b a y d ⊢
  omega

theorem inject (x : Exact B H m xs) (A : Rect K N k) :
    Function.Injective (draft A B xs).labels := by
  intro i j h
  let u : Fin (xs.map Spot.pos).length := ⟨i.val,by simpa using i.isLt⟩
  let v : Fin (xs.map Spot.pos).length := ⟨j.val,by simpa using j.isLt⟩
  have l : u=v := x.unique.get_inj_iff.mp (by simp [u,v];exact h)
  have q := congrArg Fin.val l
  exact Fin.ext q

theorem back_eq (A : Rect K N k) (B : Rect K k N) (xs : List (Spot N k K))
    (t : Fin xs.length) (j : Fin N) :
    (draft A B xs).back t j = (xs.get t).back ⬝ᵥ B.col j := by
  rw [dotProduct_comm];rfl

theorem whole (x : Exact B 1 0 xs) (A : Rect K N k) (i j : Fin N) :
    (∑ t, (draft A B xs).front i t * (draft A B xs).back t j) = (A*B) i j := by
  have e := x.evaluate (A i) j
  rw [one_mulVec,expansion,←List.ofFn_get xs,List.map_ofFn,List.sum_ofFn] at e
  simp only [back_eq]
  exact e


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
