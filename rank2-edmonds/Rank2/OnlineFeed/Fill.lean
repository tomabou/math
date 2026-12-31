import Rank2.OnlineFeed.Apply
import Rank2.Forest.Feeding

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

variable [Fintype T] [Address T] [DecidableEq T] [DecidableEq I]
    {p : ℕ} {f : Epoch.Rates} {j : Epoch.Design m n p} {z₀ : Bank A T J}

@[macro_inline] def fillFF
    (U : UniformMM.Config) (hu : U = f.feedKit)
    (x : OnlineDelay.Chips m j.block j.step j.w j.dense j.H) (hx : j.chips = some x)
    (e : I → J) (hy : ∀ i j, EC (y i j) c a)
    (t : ℕ) (ht : t = Fintype.card T) (hz : ∀ i j, EC (z₀ (position ht i) j) c b)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (hc : 65536 ≤ c) (hg : a+b+1024 ≤ c) :
    FF (f.fill j e y z₀) c 32768 := by
  have he : route U x.query x.update e y z₀ ht = f.fill j e y z₀ := by
    subst t
    rw [Epoch.Rates.fill,hx,hu]
  exact Eq.mp (congrArg (fun p => FF p c 32768) he) (routeFF U x.query x.update e hy
    t ht hz hi hj hc hg)

end Rank2.OnlineFeed

