import FastLDMI.Blocking.Pipe.Tier.Attach

/-! Amortized charge to the footprint of a single old site. -/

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
namespace Work

theorem wages (l : Permit θ N r C) (x : Room s A U pkt Y)
    (h : SiteDone s axis θ g A B k p q b U pkt z₀ z₁ Y R m ll z₂ n)
    (rr : List (Group N K)) (j : ℕ) :
    refreshCost ll rr m n j ≤ rate C k N r pkt.size * Y.size + j := by
  have t := price l h.given x h.local₀
  have u := h.given.shrink h.status
  have z := h.split.time.trans (Nat.mul_le_mul_left _ (show R.card+1 ≤ Y.size by omega))
  have a := (mass_length ll).trans h.split.total.le
  have c := concat_cost ll rr
  have j₁ : 0 < Y.size := by omega
  have b := Nat.le_mul_of_pos_right (N+1) j₁
  have y := Nat.mul_le_mul_left C b
  suffices m + n + j + 20*Y.size + 150 ≤ rate C k N r pkt.size * Y.size + j by
    unfold refreshCost
    scalar_charges
  unfold rate
  have y' := Nat.le_mul_of_pos_left ((N+1)*Y.size) l.charge
  ring_nf at t z y b y' ⊢
  omega

end Work

end
end FastLDMI.Blocking.Tree.Tier
