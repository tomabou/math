import Rank2.OnlineBristle.Fetch
import Rank2.OnlineBristle.Setup

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space UniformForest UniformForest.Queue Internal Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t : ℕ} {Y : Memory m p} {q : Meso.Delay.Handler m n p a}
    {R : Vector (Thin.Choice (Line m)) m} {r : Bristle.Index Y}
open scoped Classical

def grantCost (t m : ℕ) := 2*(t+10)*(m+1)

theorem boundCost (v : Shape m) :
    OnlineBundle.extra (t+8) v.height ≤ grantCost t m := by
  unfold OnlineBundle.extra grantCost
  rw [v.heq,show t+8+2 = t+10 by omega,Nat.mul_right_comm 2 _ (m+1)]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (OnlineShelf.bounds m).2)

@[macro_inline] def collectEC (d : OnlineDelay.Access q c t) (v : Layout Y)
    (R : Vector (Thin.Choice (Line m)) m) (k : ℕ) (hc : 8 ≤ c) (s : Shape m) :
    EC (OnlineShelf.collect q (indices Y R) (Ballot.targets Y k)) c (grantCost t m) := by
  exact Eq.mp (congrArg (fun h => EC (OnlineBundle.bundle
    (fun i => OnlineShelf.fetch q (indices Y R) (OnlineShelf.locate Y (Ballot.targets Y k) i))
    h 0) c (grantCost t m)) s.heq)
    ((OnlineBundle.bundleEC (fetchEC d v R k hc) s.height s.size 0 s.seq).mono
      le_rfl (boundCost s))

variable {S : Finset Y.nodes}

@[macro_inline] def transportEC {u v : Option Y.nodes} (h : u=v)
    {p : Code A (OnlineShelf.wire Y r u)} (e : EC p c b) :
    EC (OnlineShelf.transport Y r h p) c b := by
  subst v
  exact e

@[macro_inline] def takeEC (s : Shape m) (j : Ref Y) (hj : j.idx ∈ S) :
    EC (OnlineShelf.pick r S j.idx hj) c (2*limit m+1) := by
  have hi : j.root.val = OnlineShelf.root Y j.idx := congrArg Fin.val j.ok
  have hu : j.root.val < 0+2^s.height := by
    rw [hi,s.heq]
    exact OnlineShelf.fits ..
  let u := (OnlineBundle.getEC (V:=fun i => OnlineShelf.wire Y r (OnlineShelf.locate Y S i)) (c:=c) j.root.val s.height s.size 0 s.seq
    (Nat.zero_le _) hu).mono le_rfl (show 2*s.height+1 ≤ 2*limit m+1 by
      have := s.bound;omega)
  have e : ∀ i h (hi : i=OnlineShelf.root Y j.idx) (he : h=OnlineFast.depth 2 m)
      (hb : i < 0+2^h),
      EC (OnlineBundle.get (fun i => OnlineShelf.wire Y r (OnlineShelf.locate Y S i)) i h 0 (Nat.zero_le _) hb) c (2*limit m+1) →
      EC (OnlineShelf.pick r S j.idx hj) c (2*limit m+1) := by
    rintro _ _ rfl rfl hb e
    exact transportEC (OnlineShelf.live S hj) e
  exact e _ _ hi s.heq hu u

end Rank2.OnlineBristle

