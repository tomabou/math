import FastLDMI.Blocking.Pipe.Tier.Rent

/-! Doubled credit for appending a compressed profile. -/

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

variable {w table : Wall.Data ℓ N K}
theorem amend_time (v : Permit θ N q C) (l : Mosaic.Layout n ℓ N) (h : Function.Injective f)
    (d : height x n) (g : n*n ≤ L + N*q*(2*z+1)) (a : Rect K N k) (b : Rect K k N) :
    (amend l θ z x f a b).cost + capital (2*C) N q (amend l θ z x f a b).value ≤
      capital (2*C) N q x + 2000*C*(ℓ*L) + 4600*C*(N*q*k) + 210*N := by
  have y := extend_depth l h d a b (List.nodup_finRange k)
  have p := (settle_spec v l y g).2.2
  obtain ⟨w,_,t⟩ := extend_bounds l x f a b (List.nodup_finRange k)
  simp only [capital,w,List.length_finRange] at p t
  have z₀ := v.positive
  have u := Nat.le_mul_of_pos_left k z₀
  have r := Nat.mul_le_mul_right k (Nat.le_mul_of_pos_right N v.root_pos)
  have e := Nat.le_mul_of_pos_left (N*q*k) v.charge
  simp only [amend,Activation.lane_time,Activation.lane,if_true,callWith,sendArgs,fields,
    fetch1,pass1,returnArgs,produce,store1,capital,test1,arith1,push1,formNode]
  ring_nf at e u r t p ⊢
  omega

open Sweep Change

theorem revise_price (v : Permit θ N q C) (b : 0 < k) (h : k ≤ N)
    (d : Wall.height w n) (g : n*n ≤ L + N*q*(2*z+1)) (l : Mosaic.Layout n ℓ N)
    (A : Rect K N k) (B : Rect K k N) :
    (Sweep.revise θ l z w A B).cost + Wall.capital (2*C) N q (Sweep.revise θ l z w A B).value ≤
      Wall.capital (2*C) N q w + 2000*C*(ℓ*L) + 9000*C*(N*q*k) := by
  have p : Sweep.Price θ K k q C := offered v b h
  have x := sketch_ok p B
  have r := amend_time v l (inject x A) d g
    (draft A B (sketch θ B).value).front (draft A B (sketch θ B).value).back
  have u := Nat.mul_le_mul_left (4600*C*(N*q)) x.size
  have y := sketch_price p h B
  have t := render_cost p x.size h A B
  have a := v.positive
  have j := (Nat.le_mul_of_pos_right N b).trans
    ((Nat.le_mul_of_pos_right _ v.root_pos).trans (Nat.le_mul_of_pos_left _ v.charge))
  simp only [Sweep.revise,render_eq p x.size,callWith,fields,sendArgs,fetch1,pass1,produce,store1,returnArgs]
  ring_nf at r u y t j ⊢
  omega


theorem post_time (v : Permit θ N q C) (b : 0 < pkt.size) (h : pkt.size ≤ N)
    (d : Wall.height table n) (g : n*n ≤ L + N*q*(2*z+1)) (l : Mosaic.Layout n ℓ N)
    (sheet : Sheet N) (R S : Finset (Fin N)) :
    (Change.post θ l z table sheet R S pkt).cost +
      Wall.capital (2*C) N q (Change.post θ l z table sheet R S pkt).value ≤
      Wall.capital (2*C) N q table + 2000*C*(ℓ*L) + 9500*C*(N*q*pkt.size) := by
  have y := revise_price v b h d g l
    (Matrix.of (Change.left sheet R pkt)) (Matrix.of (Change.right sheet R S pkt))
  have u := Nat.le_mul_of_pos_right N b
  have t := (Nat.le_mul_of_pos_right (N*pkt.size) v.root_pos).trans
    (Nat.le_mul_of_pos_left _ v.charge)
  simp only [Change.post,MM.tabulate_uniform,MM.loopCost,callWith,fields,sendArgs,fetch1,pass1,store1,
    produce,returnArgs,test1,arith1]
  ring_nf at t y u ⊢
  omega


end Cash

end
end FastLDMI.Blocking.Tree.Tier
