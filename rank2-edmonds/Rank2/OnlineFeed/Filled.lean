import Rank2.OnlineFeed.Fill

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

variable [Fintype T] [Address T] [DecidableEq T] [DecidableEq I] {p : ℕ}

structure Task (A : Wire) (I J T : Type) (m n p : ℕ) where
  f : Epoch.Rates
  j : Epoch.Design m n p
  y : Bank A I J
  z : Bank A T J

@[noinline,nospecialize] def filled (g : Guard (Task A I J T m n p))
    (U : UniformMM.Config) (hu : U = g.spec.f.feedKit)
    (x : OnlineDelay.Chips m g.spec.j.block g.spec.j.step g.spec.j.w g.spec.j.dense g.spec.j.H)
    (hx : g.spec.j.chips = some x)
    (e : I → J) (hy : ∀ i j, EC (g.spec.y i j) c a)
    (t : ℕ) (ht : t = Fintype.card T) (hz : ∀ i j, EC (g.spec.z (position ht i) j) c b)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (hc : 65536 ≤ c) (hg : a+b+1024 ≤ c) :
    FF (g.spec.f.fill g.spec.j e g.spec.y g.spec.z) c 32768 :=
  fillFF U hu x hx e hy t ht hz hi hj hc hg

end Rank2.OnlineFeed

