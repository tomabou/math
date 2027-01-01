import FastLDMI.Blocking.Pipe.Tier.LiveSheet

/-! Charge explicit reads of all physical factors through the column-address table. -/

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

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

variable {s : Latch (Fin N)}
variable {V D₁ D₂ : Finset (Fin N)} {z₄ : Physical N K}
  {sheet : Sheet N} {items : List (Record N K)}

namespace Change

variable {l : Mosaic.Layout n ℓ N} {table : Wall.Data ℓ N K}

def post (θ : MM.Kernels) (l : Mosaic.Layout n ℓ N) (z : ℕ) (table : Wall.Data ℓ N K)
    (sheet : Sheet N) (R S : Finset (Fin N)) (pkt : Physical.Packet K N) :=
  let x := tabulate (Bound.given N) (fun i => tabulate (Bound.given pkt.size) (fun j =>
    Result.mk (left sheet R pkt i j) (6*fetch1+test1+pass1)))
  let y := tabulate (Bound.given pkt.size) (fun i => tabulate (Bound.given N) (fun j =>
    Result.mk (right sheet R S pkt i j) (7*fetch1+2*test1+pass1)))
  let t := Sweep.revise θ l z table (Matrix.of x.value) (Matrix.of y.value)
  Result.mk t.value (fields 7+2*callWith 4+x.cost+y.cost+callWith 6+t.cost+produce 1)

theorem post_ok (v : Permit θ N q C) (b : 0 < pkt.size) (h : pkt.size ≤ N)
    (d : Wall.height table n) (g : n*n ≤ L + N*q*z) (l : Mosaic.Layout n ℓ N)
    (sheet : Sheet N) (R S : Finset (Fin N)) :
    Wall.height (post θ l z table sheet R S pkt).value z ∧
    ∀ j i, l.block i = l.block j → (∀ c, c < i → difference sheet R S pkt i c = 0) →
      Wall.cell l (post θ l z table sheet R S pkt).value j i =
        Wall.cell l table j i + difference sheet R S pkt i j := by
  simp only [post,MM.tabulate_uniform]
  exact Sweep.revised v b h d g l (Matrix.of (left sheet R pkt)) (Matrix.of (right sheet R S pkt))

theorem post_time (v : Permit θ N q C) (b : 0 < pkt.size) (h : pkt.size ≤ N)
    (d : Wall.height table n) (g : n*n ≤ L + N*q*z) (l : Mosaic.Layout n ℓ N)
    (sheet : Sheet N) (R S : Finset (Fin N)) :
    (post θ l z table sheet R S pkt).cost +
      Wall.capital C N q (post θ l z table sheet R S pkt).value ≤
      Wall.capital C N q table + 2000*C*(ℓ*L) + 6500*C*(N*q*pkt.size) := by
  have y := Sweep.revise_price v b h d g l
    (Matrix.of (left sheet R pkt)) (Matrix.of (right sheet R S pkt))
  have u := Nat.le_mul_of_pos_right N b
  have t := (Nat.le_mul_of_pos_right (N*pkt.size) v.root_pos).trans
    (Nat.le_mul_of_pos_left _ v.charge)
  simp only [post,MM.tabulate_uniform,MM.loopCost,callWith,fields,sendArgs,fetch1,pass1,store1,
    produce,returnArgs,test1,arith1]
  ring_nf at t y u ⊢
  omega

end Change

end
end FastLDMI.Blocking.Tree.Tier
