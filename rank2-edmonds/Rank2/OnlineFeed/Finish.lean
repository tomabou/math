import Rank2.OnlineFeed.Start

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineFeed
open Online Online.Ordinal
open Forest Forest.Space Forest.Space.Builder Forest.Space.Feeder Elim Code Run Polynomial Meso.Delay OnlineRect Forest.Stripe
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J]
    [Listing I] [Listing J] {t u r : ℕ}
    {y : Bank A I J} {z : Bank A (Fin t) J} {l : Bank A (Fin r) J}

@[macro_inline] def finishEC (U : UniformMM.Config) (q s : Kernel) (t : ℕ)
    (e : Fin r ↪ J) (hy : ∀ i j, EC (y i j) c a) (hl : ∀ i j, EC (l i j) c b)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (hc : 8192 ≤ c) (hg : a+b+192 ≤ c) :
    EC (finishCode (builder U q s t I J (Fin t)) e y l) c 4096 := by
  simp only [finishCode,builder]
  emit_ec [@swapEC,@stackEC,hy,hl]

@[macro_inline] def buildEC (U : UniformMM.Config) (q s : Kernel) (t : ℕ)
    (e : Fin r ↪ J) (hy : ∀ i j, EC (y i j) c a)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (hc : 8192 ≤ c) (hg : a+256 ≤ c) :
    EC (build (builder U q s t I J (Fin t)) e y) c 8192 := by
  emit_ec [@normalizedEC,@finishEC,hy]

end Rank2.OnlineFeed

