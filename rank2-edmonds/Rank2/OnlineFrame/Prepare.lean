import Rank2.OnlineFrame.Active

/-! Precharge all packed directories against the guaranteed row scan.
The bound is uniform even when the number of rows is very small. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Forest.Space Forest.Frame.Padding Numbered
variable (s : Turn I J T) {y : Bank A I J} {z : Bank A (I ⊕ T) J}

variable [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J] [Address T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  [Numbered T] [Listing T] [Numbered J] [Listing J] [Ranked T] [Ranked J]
  {r : Input A s.Past J}

theorem forward_credits {n d j : ℕ}
    (h : 0 < n) (hd : n ≤ d*j) :
    n + 143 + 3*limit n*(n+1) + 1 ≤ 160*d*limit n*j := by
  have h₁ : 1 ≤ limit n := by unfold limit;omega
  have h₂ : n ≤ limit n * n := (Nat.one_mul _).symm.trans_le (Nat.mul_le_mul_right _ h₁)
  have h₃ : limit n ≤ limit n * n :=
    (Nat.mul_one _).symm.trans_le (Nat.mul_le_mul_left _ h)
  have h₄ := Nat.mul_le_mul_left (limit n) hd
  rw [Nat.mul_assoc 3,Nat.mul_succ,show 160*d*limit n*j = 160*(limit n*(d*j)) by ring]
  omega

@[macro_inline] def occupied (n d : ℕ) (q : Range s.Next)
    (he : 0 < Fintype.card s.Next)
    (hn : Fintype.card s.Next ≤ n) (hs : Address.span s.Next ≤ n)
    (hj : Fintype.card J ≤ n) (ht : Address.span J ≤ n)
    (hd : n ≤ d * Fintype.card J)
    (L : Labels s.Past J) (u : Inputs r c b)
    (v : ∀ i j, EC (y i j) c b) (w : ∀ i j, EC (z i j) c b)
    (hc : 5*b+1600 ≤ c) (hf : Listing.fee J ≤ 32) (hx : Listing.fee T ≤ 16) :

    FF (s.update L r y z) (c+64+160*d*limit n) 0 := by
  let t := fun _ : Unit => offices s q
  have hw := offices_cost s q n (by omega) hn hs hj ht
  have hr : (t ()).work ≤ 3*limit n*(n+1)*16384 :=
    hw.1.trans (by
      rw [show 3*limit n*(n+1)*16384 = 49152*limit n*(n+1) by ring]
      gcongr
      exact (by decide : 45000 ≤ 49152))
  let a := preload (P:=fun _ => True) t trivial hr hw.2
    (fun r _ => active s r he L u v w hc hf hx)
  exact absorb a (floor_cost s L he)
    (by have := forward_credits (he.trans_le hn) hd;omega)

end Rank2.OnlineFrame
