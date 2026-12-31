import Rank2.OnlineCache.Read
import Rank2.OnlineCache.Reset
import Rank2.OnlineSchedule.Blueprint
import Rank2.Forest.SpliceMain

/-! The option used in the correctness proof always records an
actual rectangular routine on the execution path. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open OnlineDelay OnlineSchedule

variable [Fintype I] {o : Handler m n p a} {e : I → Fin p} {z : I → Line m}
  {u : ℕ} {ks : Option (Chips m b d w u H)}

@[macro_inline] def firstKernel (hr : Room m n p b d w H) (hs : s ≤ m)
    (q : Forest.Thin.Choice (Fin p)) (hi : Fintype.card I ≤ 8*b)
    (hq : Fintype.card (I ⊕ Fin q.1) ≤ 8*b)
    (ch : Chips m b d w u H) (hx : ks = some ch)
    (x : Access o c t) (v : Source e)
    (d₀ s₀ : ℕ) (hd : d₀=d) (hs' : s₀=s) (hc : 4096 ≤ c) :
    EC (right_reset ks hr hs hi hq o e (Sum.elim e q.2)) c (t+2048) := by
  rw [hx]
  change EC (terminal d s ch.update o e (Sum.elim e q.2)) c _
  let r := ch.update
  change EC (terminal d s r o e (Sum.elim e q.2)) c _
  rw [←hd,←hs']
  exact readOne d₀ s₀ r x v q hc

@[macro_inline] def mainKernel (hr : Room m n p b d w H) (hs : s ≤ m)
    (q : Forest.Thin.Choice (Line m)) (hi : Fintype.card I ≤ 4*b)
    (hq : Fintype.card (I ⊕ Fin q.1) ≤ 4*b)
    (ch : Chips m b d w u H) (hx : ks = some ch)
    (x : Access o c t) (y : Queue.Layout Y) (w' : Queue.Layout Z) (v : Source z)
    (d₀ s₀ : ℕ) (hd : d₀=d) (hs' : s₀=s) (hc : 4096 ≤ c) :
    EC (main_reset ks hr hs hi hq o Y Z z (Sum.elim z q.2)) c (2*t+4160) := by
  rw [hx]
  let r := ch.update
  change EC (primary d s r o Y Z z (Sum.elim z q.2)) c _
  rw [←hd,←hs']
  exact readMain d₀ s₀ r x y w' v q hc

end Rank2.OnlineCache
