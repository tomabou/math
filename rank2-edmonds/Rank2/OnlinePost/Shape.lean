import Rank2.OnlinePost.Service
import Rank2.OnlineLoop.Pass

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
namespace Rank2.OnlinePost
open Forest Forest.Epoch Forest.Circuit Online OnlineAssets OnlineSchedule
open UniformForest UniformForest.Interior
open scoped Classical

variable {n p m b k c t a d N l u w : ℕ} {A B : Wire}
    {f : Rates} {j : Design m n p} {X : Assets f d m p}
    {s : Lane m p} {e : Departure s} {r : Link A e d n}
    {q o : Thin.Choice (Fin p)}

open Link
variable {y : Code A (Top e q)}

@[macro_inline] def scaleBlueprint (z : Blueprint f j c t) (h : c ≤ k) :
    Blueprint f j k t :=
  Guard.call (P:=fun f₀ => Blueprint f₀ j c t → Blueprint f₀ j k t)
    (fun F => Guard.call
      (P:=fun j₀ => Blueprint F.spec j₀ c t → Blueprint F.spec j₀ k t)
      (fun J z => OnlineLoop.adjustPlan F J z h) j) f z

def shapeFee (m t : ℕ) :=
  1 + Exterior.overhead m (slots t) (slots t) + 2 + scanFee m t + 1

@[macro_inline] def shape
    (v : Trip e) (u : Program X (actor c t) t) (z : Blueprint f j (actor c t) t)
    (he : s.delay+e.size ≤ j.block) (x : Files r (actor c t) a)
    (l₀ : EC y (actor c t) a) (g : Arrangement (entry e q))
    (ha : a ≤ 48) (hn : stage c t ≤ N)
    (h : Proceed d e f j (stage c t) (slots t) N b) :
    GF (Link.shape r X j he y) viewScene N (b+shapeFee m t) := by
  have hw : 131072+64*t ≤ actor c t := by unfold actor;omega
  have hs : actor c t ≤ stage c t := by unfold actor stage;omega
  have hf : Exterior.factor (actor c t) ≤ N := by
    unfold Exterior.factor actor
    unfold stage at hn
    omega
  unfold Link.shape
  refine GF.mono (GF.bind
    ((unfoldTop v u z he x l₀ g (by omega) hw).retain.mono hf le_rfl)
    (b':=b+scanFee m t) ?_) le_rfl (by unfold shapeFee;omega)
  intro packet
  exact Service.invoke (A:=Both A (Expansion.Columns m p)) (N:=N) (b:=b)
    (f:=f) (j:=j) (e:=e) (q:=q) (r:=r.pull .fst)
    (w₀:=.snd) (y:=Code.seq .fst y) (c:=stage c t) (a:=1+a+1) (t:=t)
    v (scaleBlueprint z hs) he ((x.pull EC.fst).mono hs le_rfl)
    packet (EC.snd.up (by omega)) ((EC.fst.seq l₀).mono hs le_rfl)
    g (by omega) (hw.trans hs) hn h

@[macro_inline] def first
    (v : Trip e) (u : Program X (actor c t) t) (z : Blueprint f j (actor c t) t)
    (he : s.delay+e.size ≤ j.block) (x : Files r (actor c t) a)
    (l₀ : EC y (actor c t) a) (ha : a ≤ 48) (hn : stage c t ≤ N)
    (h : Proceed d e f j (stage c t) (slots t) N b) :
    GF (if Function.Injective (entry e q) then
        Link.shape r X j he y else .fail) viewScene N
      (b+shapeFee m t+4096*(m+1)) := by
  letI := v.crew.cols.numbering
  exact Arrange.protect (Sum.elim v.crew.finalMap q.2)
    (by rw [v.crew.finalOK];rfl) j.right (fun g => shape v u z he x l₀ g ha hn h)

end Rank2.OnlinePost
