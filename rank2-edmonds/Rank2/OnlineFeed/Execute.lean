import Rank2.OnlineFeed.Finish
import Rank2.Online.Initial
import Rank2.OnlineFeed.Supply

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

@[macro_inline] def insertFF (U : UniformMM.Config) (q s : Kernel) (t : ℕ)
    (e : I → J) (hy : ∀ i j, EC (y i j) c a)
    {z : Bank A (Fin t) J} (hz : ∀ i j, EC (z i j) c b)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (hc : 65536 ≤ c) (hg : a+b+512 ≤ c) :
    FF (insert (builder U q s t I J (Fin t)) e y z) c 16384 := by
  have ht : Listing.fee (Fin t) ≤ 64 := by change 1 ≤ 64;decide
  have hs : OnlineThin.basisCost ≤ c := hc
  refine FF'.mono (FF'.keep (b':=1+(1+1024+1)+1+0+1+(8192+1)+1) (firstEC U q s t e hy hz hi hj (by omega) (by omega)) ?_) le_rfl ?_
  refine FF'.bind (view:=id) (b':=8192+1)
    (OnlineThin.parseFF ht (by omega : Listing.fee J ≤ 64)
      ((OnlineThin.solverEC U (width t) (Fin t) J ht (by omega)).mono hs le_rfl)
      EC.snd hs) ?_
  intro p
  exact FF'.send (view:=id) p (buildEC U q s t p.2 hy hi hj (by omega) (by omega))
  all_goals omega

@[macro_inline] def loadFF (U : UniformMM.Config) (q s : Kernel) (t : ℕ)
    (e : I → J) (hy : ∀ i j, EC (y i j) c a)
    {z : Bank A (Fin t) J} (hz : ∀ i j, EC (z i j) c b)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (hc : 65536 ≤ c) (hg : a+b+1024 ≤ c) :
    FF (load (builder U q s t I J (Fin t)) e y z) c 32768 := by
  refine FF'.mono (FF'.keep (EC.firstTab t (Fintype.card_fin t).symm (fun i => EC.tab (hz i) (by omega))
    (by simp only [Auto.feeFin]; omega)) (insertFF U q s t e
      (fun i j => EC.fst.seq (hy i j))
      (b:=0) (fun i j => (EC.snd.atIdx i (by omega)).atIdx j (by omega))
      hi hj hc (by omega))) le_rfl (by simp only [Auto.feeFin];omega)

end Rank2.OnlineFeed

