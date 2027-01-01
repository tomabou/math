import FastLDMI.Blocking.Pipe.Tier.Retable

/-! Output-sensitive aggregate correction price. -/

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



namespace Front
open Mosaic Wall
open Physical (Stroke)
variable {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {p : ℕ} {x : Wall.Data ℓ N K}
    {f : Fin k → Fin N} {sheet : Sheet N} {pkt : Physical.Packet K N}

variable {u₀ : Physical N K} {i₀ i₁ : Fin N}
    {tail : Wall.Data ℓ N K} {xs ys zs : List (Physical.Stroke N K)}
    {ix : List (Fin N)}

theorem retable_cost (e : 0 < N) (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ys : List (Stroke N K)) (v : a ≤ b) (d : b ≤ N) :
    (retable l x h ys a b).cost ≤ 1000*N*((h+ys.length+1)*(b-a+1)) := by
  have t := (MM.tabulate_spec (Bound.given ℓ) (resplice h ys x)
    (fun i => (spliced h ys x i).2)).2
  obtain ⟨m,u,_⟩ := issueIds_spec (show a+(b-a) ≤ N by omega)
  have y := crossing_cost e l x h ys (ids N a b).value
  rw [show (ids N a b).value.length = b-a from m] at y
  have i := (Nat.le_mul_of_pos_left ℓ l.positive).trans l.covers.le
  have j := Nat.mul_le_mul_right h i
  have k := Nat.mul_le_mul_right ys.length i
  have b₁ : b-a ≤ N := by omega
  simp only [retable,ids,MM.loopCost,fields,callWith,arith1,fetch1,produce,store1,
    sendArgs,pass1,returnArgs] at y t ⊢
  ring_nf at j k y t ⊢
  omega

theorem empty_charges (x : Data ℓ N K) (ys : List (Stroke N K)) (l : Mosaic.Layout n ℓ N)
    (d : a ≤ N) :
    (retable l x 0 ys a a).value = lift x ys := by
  rw [retabled]
  congr 2
  ext j i
  rw [crossed]
  simp [mem_ids le_rfl d]


end Front

end
end FastLDMI.Blocking.Tree.Tier
