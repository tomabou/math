import Rank2.OnlineDelay.Contract

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineFeed
open Online Online.Ordinal
open Forest MM Code Run OnlineRect Forest.Stripe
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J] [Numbered T]
    {q : Kernel}

theorem transposed (h : OnlineRect.Inner q m b d w H) (hk : 0 < k)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ m) (ht : Fintype.card T ≤ k*d) :
    MM.Valid (MM.swap (q.sum J I T k)) (77*k*w) (H+k) := by
  unfold Kernel.sum
  rw [h.size]
  have hp := contract_ok (h.valid J I hj hi) h.cost hk hj hi ht
  have hb := h.cost.inflate hk
  have h₁ := matCost_le ((Nat.mul_le_mul hj ht).trans hb.left) (hj.trans hb.large)
  have h₂ := matCost_le ((Nat.mul_le_mul ht hi).trans hb.right) (ht.trans hb.narrow)
  have h₃ := matCost_le ((Nat.mul_le_mul hi hj).trans hb.swap.outer) (hi.trans hb.middle)
  exact (MM.swap_ok hp).weaken (by ring_nf;omega) le_rfl

variable [Address T] [Listing I] [Listing J] [Listing T]

@[noinline,nospecialize] def swapEC (q : Kernel) (k : ℕ)
    (hc : 8192 ≤ c) (hf : Listing.fee I+Listing.fee J+Listing.fee T ≤ 128) :
    EC (MM.swap (q.sum J I T k)) c 2048 := by
  emit_ec [@Kernel.sumEC]

end Rank2.OnlineFeed

