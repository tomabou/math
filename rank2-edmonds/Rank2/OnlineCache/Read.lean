import Rank2.OnlineCache.Ledger
import Rank2.OnlineCache.TerminalEC
import Rank2.OnlineCache.PrimaryEC

/-! Growing a pivot list once or twice changes the enumeration
fee by at most four units. The stored header supplies both the
base enumerator and the constant-time column map. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}


variable {o : Handler m n p a} {e : I → Fin p} {z : I → Line m}

@[macro_inline] def readOne [fi : Fintype I] (d s : ℕ) (r : OnlineRect.Kernel)
    (x : OnlineDelay.Access o c t) (u : Source e)
    (q : Forest.Thin.Choice (Fin p)) (hc : 4096 ≤ c) :
    EC (terminal d s r o e (Sum.elim e q.2)) c (t+2048) := by
  letI := u.key
  letI := u.list
  have hi := u.charge
  have hf : fi = u.finite := Subsingleton.elim _ _
  rw [←u.valid,hf]
  letI := u.finite
  exact terminalEC d s r x u.point (Sum.elim u.point q.2) (by omega)
    (by change Listing.fee I+1+1 ≤ 64;omega) hc

@[macro_inline] def readTwo [fi : Fintype I]
    (x : OnlineDelay.Access o c t) (u : Source e)
    (q l : Forest.Thin.Choice (Fin p)) (hc : 4096 ≤ c) :
    EC (append o (Sum.elim e q.2) (Sum.elim (Sum.elim e q.2) l.2)) c (t+512) := by
  letI := u.key
  letI := u.list
  have hi := u.charge
  have hf : fi = u.finite := Subsingleton.elim _ _
  rw [←u.valid,hf]
  letI := u.finite
  exact appendEC x (Sum.elim u.point q.2) (Sum.elim (Sum.elim u.point q.2) l.2)
    (by change Listing.fee I+1+1 ≤ 64;omega)
    (by change Listing.fee I+1+1+1+1 ≤ 64;omega) hc

@[macro_inline] def readMain [fi : Fintype I] (d s : ℕ) (r : OnlineRect.Kernel)
    (x : OnlineDelay.Access o c t) (y : Queue.Layout Y) (v : Queue.Layout Z)
    (u : Source z) (q : Forest.Thin.Choice (Line m)) (hc : 4096 ≤ c) :
    EC (primary d s r o Y Z z (Sum.elim z q.2)) c (2*t+4160) := by
  letI := u.key
  letI := u.list
  have hi := u.charge
  have hf : fi = u.finite := Subsingleton.elim _ _
  rw [←u.valid,hf]
  letI := u.finite
  exact primaryEC d s r x y v u.point (Sum.elim u.point q.2) (by omega)
    (by change Listing.fee I+1+1 ≤ 64;omega) hc

end Rank2.OnlineCache
