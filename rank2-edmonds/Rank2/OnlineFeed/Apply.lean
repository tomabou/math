import Rank2.OnlineFeed.Execute
import Rank2.OnlineLocal.Guard

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Rank2.OnlineFeed
open Online Online.Ordinal
open Forest Forest.Space Forest.Space.Builder Forest.Space.Feeder Elim Code Run Polynomial Meso.Delay OnlineRect Forest.Stripe
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J]
    [Listing I] [Listing J] {t u r : ℕ}
    {y : Bank A I J} {z : Bank A (Fin t) J} {l : Bank A (Fin r) J}

@[noinline,nospecialize] def runJob (U : UniformMM.Config) (q s : Kernel) (t : ℕ)
    (e : I → J) (g : Guard (Bank A I J × Bank A (Fin t) J))
    (hy : ∀ i j, EC (g.spec.1 i j) c a)
    (hz : ∀ i j, EC (g.spec.2 i j) c b)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (hc : 65536 ≤ c) (hg : a+b+1024 ≤ c)
    [Field K] [DecidableEq K] (h : K → ℕ) (x : Storage A K) :=
  (loadFF U q s t e hy hz hi hj hc hg).run h x

@[noinline,nospecialize] def job (U : UniformMM.Config) (q s : Kernel) (t : ℕ)
    (e : I → J) (g : Guard (Bank A I J × Bank A (Fin t) J))
    (hy : ∀ i j, EC (g.spec.1 i j) c a)
    (hz : ∀ i j, EC (g.spec.2 i j) c b)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (hc : 65536 ≤ c) (hg : a+b+1024 ≤ c) :
    FF (load (builder U q s t I J (Fin t)) e g.spec.1 g.spec.2) c 32768 where
  run h x := runJob U q s t e g hy hz hi hj hc hg h x
  ok := (loadFF U q s t e hy hz hi hj hc hg).ok
  same := (loadFF U q s t e hy hz hi hj hc hg).same

@[macro_inline] def routeFF [Fintype T] [Address T]
    {z : Bank A T J} (U : UniformMM.Config) (q s : Kernel)
    (e : I → J) (hy : ∀ i j, EC (y i j) c a)
    (t : ℕ) (ht : t = Fintype.card T) (hz : ∀ i j, EC (z (position ht i) j) c b)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (hc : 65536 ≤ c) (hg : a+b+1024 ≤ c) :
    FF (route U q s e y z ht) c 32768 :=
  Guard.call (P:=fun g : Bank A I J × Bank A (Fin t) J =>
    (∀ i j, EC (g.1 i j) c a) → (∀ i j, EC (g.2 i j) c b) →
    Listing.fee I ≤ 32 → Listing.fee J ≤ 32 → 65536 ≤ c → a+b+1024 ≤ c →
    FF (load (builder U q s t I J (Fin t)) e g.1 g.2) c 32768)
    (job U q s t e) (y,fun i j => z (position ht i) j) hy hz hi hj hc hg

end Rank2.OnlineFeed

