import Rank2.OnlineCache.Primary
import Rank2.OnlineCache.AdjustEC

/-! Read each representative via the forest header. No enumeration
of tree nodes is needed for these queries. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Meso.Cache Forest.Cup OnlineBristle
variable [Fintype I] [Fintype T] [Address I] [Address T] [Listing I] [Listing T]
  {q : Handler m n p a}

@[macro_inline] def primaryEC (d s : ℕ) (r : OnlineRect.Kernel)
    (z : OnlineDelay.Access q c t) (y : Queue.Layout Y) (w : Queue.Layout Z)
    (e : I → Line m) (f : T → Line m)
    (hi : Listing.fee I ≤ 64) (ht : Listing.fee T ≤ 64) (hc : 4096 ≤ c) :
    EC (primary d s r q Y Z e f) c (2*t+4160) := by
  have hf : Listing.fee (Fin n) ≤ 32 := by change 1 ≤ 32;decide
  have hl : Listing.fee (Line m) ≤ 32 := by change 3 ≤ 32;decide
  unfold primary
  rw [← funext (representative_eq y.valid),← funext (representative_eq w.valid)]
  refine EC.mono (c:=c) (a:=(16+(t+2048)+1)+(16+(t+2048)+1)+1)
    ?_ le_rfl (by omega)
  refine EC.pair (EC.seq (a:=16) ?_ ?_) (EC.seq (a:=16) ?_ ?_)
  · emit_ec
  · exact adjusted e (representative y.physical ∘ e) f (representative w.physical ∘ f)
      r d hf hl hi ht (Maps.main y _) (Maps.main w _)
      (EC.fst.mono le_rfl (by decide))
      (((EC.snd.seq EC.snd).seq EC.fst).mono le_rfl (by decide))
      (fun b => z.left b (show 1 ≤ 32 by decide) Subtype.val) hc
  · emit_ec
  · exact adjusted e (representative y.physical ∘ e) f (representative w.physical ∘ f)
      r d hl hl hi ht (Maps.main y _) (Maps.main w _)
      ((EC.snd.seq EC.fst).mono le_rfl (by decide))
      (((EC.snd.seq EC.snd).seq EC.fst).mono le_rfl (by decide))
      (fun b => z.core b (show 1 ≤ 32 by decide) Subtype.val) hc

end Rank2.OnlineCache
