import Rank2.OnlineCache.Terminal
import Rank2.OnlineCache.AdjustEC

/-! The right-hand cache only needs the basis streams. Both stages
use the explicit handler, including its independent cardinality and
address arguments. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Meso.Cache Forest.Cup

variable [Fintype I] [Fintype T] [Address I] [Address T] [Listing I] [Listing T]
  {q : Handler m n p a}

@[macro_inline] def terminalEC (d s : ℕ) (r : OnlineRect.Kernel)
    (z : OnlineDelay.Access q c t) (e : I → Fin p) (f : T → Fin p)
    (hi : Listing.fee I ≤ 64) (ht : Listing.fee T ≤ 64) (hc : 4096 ≤ c) :
    EC (terminal d s r q e f) c (t+2048) := by
  have hf : Listing.fee (Fin p) ≤ 32 := by change 1 ≤ 32;decide
  have hl : Listing.fee (Line m) ≤ 32 := by change 3 ≤ 32;decide
  refine adjusted e e f f r d hl hf hi ht (Maps.term _) (Maps.term _)
    ?_ ?_ (fun b => z.right b (show 1 ≤ 32 by decide) Subtype.val) hc
  · exact (EC.snd.seq EC.fst).mono le_rfl (by decide)
  exact ((EC.snd.seq EC.snd).seq EC.snd).mono le_rfl (by decide)

@[macro_inline] def appendEC (z : OnlineDelay.Access q c t)
    (e : I → Fin p) (f : T → Fin p)
    (hi : Listing.fee I ≤ 64) (ht : Listing.fee T ≤ 64) (hc : 4096 ≤ c) :
    EC (append q e f) c (t+512) := by
  have hf : Listing.fee (Fin p) ≤ 32 := by change 1 ≤ 32;decide
  have hl : Listing.fee (Line m) ≤ 32 := by change 3 ≤ 32;decide
  refine EC.mono (c:=c) (a:=256+(1+(1+t+1)+36)+1)
    (dispatch e e f f (Maps.term _) (Maps.term _) hi hf ht
      (fun x hx => ?_) (by omega)) le_rfl (by omega)
  exact recalled (pull:=fun b => .seq .fst (q.right b Subtype.val)) x hx hl
    hc (fun _ _ => EC.snd) (fun b => EC.fst.seq (z.right b (show 1 ≤ 32 by decide) Subtype.val))

end Rank2.OnlineCache
