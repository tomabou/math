import Rank2.OnlineInner.Bag
import Rank2.Internal.ResidualSpeed
import Rank2.OnlineWeight.Source

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Cut.Docket
variable {m d k L c a b : ℕ} {A B : Wire}


def openEC (d m : ℕ) : EC (openF d m) permit 32 := by
  emit_ec [@layoutEC,loadEC]

def graphEC (d m : ℕ) : EC (graph d m) permit 4 := by emit_ec

def yesEC (m : ℕ) : EC (yes (A:=A) m) permit 4 := by emit_ec

@[macro_inline] def detectEC {p : Code A (Docket d m)} {σ : Fin k → SiteAddr A m}
    (e : EC p permit a) (f : ∀ i, EC (σ i) permit b)
    (hd : 6 ≤ d) (hc : 3*a+b+64 ≤ permit) :
    EC (detect p σ hd) permit 64 := by
  emit_ec [e,f,testEC,@sampleEC]

@[macro_inline] def offerEC {p : Code A (Docket d m)} {σ : Fin k → SiteAddr A m}
    (e : EC p permit a) (f : ∀ i, EC (σ i) permit b)
    (hd : 6 ≤ d) (hc : 3*a+b+128 ≤ permit) :
    EC (give p σ hd) permit 8 := by
  emit_ec [e,f,@scatterEC,@sampleEC,searchSix]

def tinyEC (hd : 6 ≤ d) (o : Fin m) : EC (tiny hd o) permit 64 := by
  emit_ec [openEC,@detectEC,@offerEC,@emptyEC]

def answerEC (need : Bool) (hd : 6 ≤ d) (m : ℕ) :
    EC (answer need hd m) permit 0 := by
  emit_ec [@offerEC,@emptyEC,@yesEC]

def primeEC (S : OnlineWeight.Scheme) (need : Bool) (hd : 6 ≤ d) (o : Fin m) :
    EC (prime need hd (S.solve d o need)) permit 544 := by
  emit_ec [@answerEC,@OnlineWeight.Scheme.solverEC]

def outerCheck (d m : ℕ) : EC (level d m) permit 0 := by
  emit_ec [@EC.allTests,@dataEC,@twoEC,inspectTwo]

def outerParents (d : ℕ) (o : Fin m) : EC (parents d o) permit 64 := by
  emit_ec [graphEC,@Breadth.orderEC]

def outerScan (hd : 6 ≤ d) (o : Fin m) : EC (scan hd o) permit 128 := by
  emit_ec [@outerParents,@detectEC,@offerEC,@fourEC,@emptyEC,@EC.scan]

def primeCheck (d : ℕ) (hm : 5 ≤ m) : EC (isPrime d hm) sweepCap 16 :=
  ((EC.fst.seq ((graphEC d m).mono (by decide) le_rfl)).seq
    (Bags.isPrime hm)).up (by decide)

end Rank2.OnlineInner
