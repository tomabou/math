import Rank2.OnlinePost.Basics
import Rank2.UniformForest.Proceed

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

open Exterior
variable {g : Code A (Meso.Tables n p m)}

@[macro_inline] def berth (v : Trip e) (a : Program X c t) :
    FF' (Rebuild.boundary X.wake e.flight.ledger) BerthData.view 4128 (berthExtra m) := by
  rw [a.wake]
  exact Exterior.berth d a.min v.crew.files.known.layout.valid v.law v.posted

@[macro_inline] def replace
    (y : Files r N a) (v : Trip e) (u : Program X c t)
    (z : EC g N b) (hn : 4128 ≤ N) :
    GF (Link.replace X r g) viewScene N (4096*(m+1)+6*a+3*b+40) := by
  unfold Link.replace
  refine GF.mono (GF.bind
    (FF'.after (y.raw z) ((berth v u).mono hn le_rfl)).retain (b':=2*(1+a+1)+(1+b+1)+1+5+1)
    ?_) le_rfl (by have := berthExtra_le m;omega)
  intro i
  exact GF.send (view:=viewScene) (.inl i) ((y.pull EC.fst).repack (EC.fst.seq z) EC.snd)

@[macro_inline] def overflow
    (y : Files r c a) (v : Trip e) (u : Program X c t)
    (z : Blueprint f j c t) (hb : s.delay ≤ j.block) (hn : 4128+c ≤ N) :
    GF (Link.overflow j X r hb) viewScene N (4096*(m+1)+7*a+t+80) := by
  have h := show c ≤ N by omega
  exact GF.mono (GF.keep ((y.dense v z hb).mono h le_rfl)
    (replace (y.pull EC.fst |>.mono h le_rfl) v u EC.snd (by omega))) le_rfl (by omega)

end Rank2.OnlinePost
