import Rank2.OnlineCache.ServeEC
import Rank2.OnlineCache.Adjust
import Rank2.OnlineDelay.Execution
import Rank2.Auto.Emit

/-! Evaluation with a registered fixed rectangular kernel. All
dependent subset types below carry their actual stream addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Meso.Cache Forest.Stripe
variable [Fintype I] [Fintype J] [Address I] [Address J] [Listing I]
    [DecidableEq J] {e f : Finset J}
    {o : Update m n p s I J} {z : Refill m n p a I J}

@[macro_inline] def retainedBy (e : Finset J) {q : MM.Product I e (Line s)}
    (v : EC q c 1024)
    (hc : EC o.col c 8) (hr : EC o.row c 8)
    (hi : Listing.fee I ≤ 32) (h : 4096 ≤ c) :
    EC (o.inheritAll e q) c 1536 := by
  have he : Listing.fee ↥e = 1 := rfl
  emit_ec [hc,hr,v]

@[macro_inline] def retained (e : Finset J) (r : OnlineRect.Kernel) (d : ℕ)
    (hc : EC o.col c 8) (hr : EC o.row c 8)
    (hi : Listing.fee I ≤ 32) (h : 4096 ≤ c) :
    EC (o.inheritAll e (r.sum I e (Line s) (steps d s))) c 1536 := by
  have he : Listing.fee ↥e = 1 := rfl
  have hs : Listing.fee (Line s) ≤ 16 := by
    simp [Line,Online.Auto.feeProd,Online.Auto.feeFin]
  exact retainedBy e (r.sumEC I e (Line s) (steps d s) h (by omega)) hc hr hi h

variable [Numbered J]

@[macro_inline] def recalled (u : Book J) (hu : Good u e f)
    (hi : Listing.fee I ≤ 32) (h : 4096 ≤ c)
    {old : Code A (Mat I e)} {pull : ∀ t : Finset J, Code A (Mat I t)}
    (eo : ∀ b : Finset J, b=e → EC old c a)
    (ep : ∀ b, EC (pull b) c t) :
    EC (delivered (f:=f) old (pull (f \ e))) c (a+t+36) := by
  have ee : EC (pull (f \ e)) c t := by
    rw [← hu.missing]
    exact ep u.more
  refine EC.mono (c:=c) (a:=a+t+1+33+1)
    (((eo u.kept hu.old).pair ee).seq ?_) le_rfl (by omega)
  rw [← hu.old,← hu.new]
  exact uniteEC I u.kept u.next u.mask hu.bits hi (by omega)

variable [Listing J] {U : Type} [Fintype U] [Fintype T]
    [Address U] [Address T] [Listing U] [Listing T]

@[macro_inline] def adjusted (i k : U → J) (j l : T → J)
    (r : OnlineRect.Kernel) (d : ℕ)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (hu : Listing.fee U ≤ 64) (ht : Listing.fee T ≤ 64)
    (he : Maps i k e) (hf : Maps j l f)
    (hc : EC o.col c 8) (hr : EC o.row c 8)
    (hz : ∀ b, EC (z b) c t) (h : 4096 ≤ c) :
    EC (adjust e f i k j l r d o z) c (t+2048) := by
  refine EC.mono (c:=c) (a:=256+(1+1536+1+(1+t+1)+36)+1)
    (dispatch i k j l he hf hu hj ht (fun x hx => ?_) (by omega)) le_rfl (by omega)
  refine recalled (pull:=fun b => .seq .fst (z b)) x hx hi h
    (a:=1+1536+1) (t:=1+t+1) ?_ (fun b => EC.fst.seq (hz b))
  intro b hb
  rw [← hb]
  exact EC.snd.seq (retained b r d hc hr hi h)

end Rank2.OnlineCache
