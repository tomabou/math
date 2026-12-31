import Rank2.OnlinePost.Site

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlinePost
open Forest Forest.Epoch Forest.Circuit Online OnlineAssets OnlineSchedule
open UniformForest UniformForest.Interior
open scoped Classical

variable {n p m b k c t a d N l u w : ℕ} {A B : Wire}
    {f : Rates} {j : Design m n p} {X : Assets f d m p}
    {s : Lane m p} {e : Departure s} {r : Link A e d n}
    {q o : Thin.Choice (Fin p)}

open Exterior Link

@[macro_inline] def machine (u : Program X c t) (hc : 2048 ≤ c) :
    Activation.Machine X.wake c :=
  Eq.mp (congrArg (fun r => Activation.Machine r c) u.wake.symm)
    (Activation.machine d m u.min hc)

@[macro_inline] def resize {I : Type} [Fintype I] {g : I → Fin p}
    {w₀ : Bank A (Line m) I} (u : Activation.Inlet g w₀ c 0) :
    Activation.Inlet g w₀ c b where
  size := u.size
  count := u.count
  columns := u.columns
  spec := u.spec
  read i j := (u.read i j).up (Nat.zero_le _)

abbrev PacketView (v : Trip e) (q : Thin.Choice (Fin p)) :=
  Exterior.Packet v.law s.berth.pins (entry e q)

@[macro_inline] def unfoldTop
    (v : Trip e) (u : Program X c t) (z : Blueprint f j c t)
    (he : s.delay+e.size ≤ j.block) (x : Files r c a)
    {w₀ : Code A (Top e q)} (w : EC w₀ c a) (g : Arrangement (entry e q))
    (ha : a ≤ 64) (hc : 131072+64*t ≤ c) :
    FF' (Link.unfoldTop r X j he q w₀)
      (Packet.shape (law:=v.law) (s:=s.berth.pins) (f:=entry e q))
      (Exterior.factor c) (overhead m (slots t) (slots t)) :=
  online (machine u (by omega)) (Files.desk v z he x ha hc) (Files.display v z he x ha)
    (resize (inlet g (w.seq EC.snd) (by omega))) v.crew.files.known.layout.valid
    v.crew.files.pin.correct v.law v.posted (by omega)

end Rank2.OnlinePost
