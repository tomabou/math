import FastLDMI.Blocking.Pipe.Tier.Solo

/-! Correctness and primitive operation count for a square chunk. -/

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

theorem solo_value (x : Price θ K k q C) (B : Rect K k N) (H : Sq K k) (m : ℕ) :
    let r := (MM.Schur.eliminate θ.wide (H*slice B m)).value
    (solo θ B H m).value = (peel H (H*slice B m) r.1,chosen B H m r) := by
  simp only [solo,read,lower,MM.tabulate_uniform]
  change (Matrix.of (fun i j => H i j -
    (compute θ (compute θ H (slice B m)).value
      (compute θ (MM.Schur.eliminate θ.wide (compute θ H (slice B m)).value).value.1 H).value
    ).value i j),_) = _
  simp only [value x]
  rfl

theorem solo_price (x : Price θ K k q C) (B : Rect K k N) (H : Sq K k) (m : ℕ) :
    (solo θ B H m).cost ≤ 500*C*(k*k*q) := by
  let e := H*Matrix.of (slice B m)
  let r := MM.Schur.eliminate θ.wide e
  have y := emit_time N m e (r.value.1 * H) r.value.2.1.2 (List.finRange k)
  have b := x.solver e
  have h := x.product
  have p := x.positive
  have d := Nat.le_mul_of_pos_right k p
  have u := (Nat.le_mul_of_pos_right (k*k) x.rate).trans (Nat.le_mul_of_pos_left _ x.fixed)
  unfold r e at *
  simp only [solo,read,lower,MM.tabulate_uniform,value x,List.length_finRange,callWith,fields,sendArgs,
    fetch1,pass1,store1,produce,returnArgs,test1,arith1,MM.loopCost] at y ⊢
  ring_nf at h b y d u ⊢
  omega

theorem solo_length (x : Price θ K k q C) (B : Rect K k N) (H : Sq K k) (m : ℕ) :
    (solo θ B H m).value.2.length ≤ k := by
  rw [solo_value x]
  have y := MM.Schur.eliminate_valid x.good (H*slice B m)
  exact (short y (List.nodup_finRange k)).trans
    ((rank_le_card_width _).trans_eq (Fintype.card_fin _))


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
