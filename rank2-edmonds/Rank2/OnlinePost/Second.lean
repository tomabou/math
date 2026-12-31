import Rank2.OnlinePost.Bypass
import Rank2.OnlinePost.Finished
import Rank2.OnlinePost.Up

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
variable {y : Code A (Top e q)} {w₀ : Code A (Expansion.Columns m p)} {i : Code A (Supply e q o)}

/-- On the second fill the current pivot numbering has two appended
segments. A duplicate or overlong map goes to the logical failure
branch and never reaches a hidden choice of enumeration. -/
@[macro_inline] def second
    (v : Trip e) (z : Blueprint f j c t)
    (he : s.delay+e.size ≤ j.block) (x : Files r c a)
    (packet : PacketView (q:=q) v) (u : Budget.Payment packet.shape)
    (w : EC w₀ c a) (l₀ : EC i c a) (g : Arrangement (entry e q))
    (ha : a ≤ 64) (hc : 131072+64*t ≤ c)
    (hn : c ≤ N) (h : Proceed d e f j c (slots t) N b) :
    GF (if Function.Injective (finalMap e q o) then
      Link.finish r f j he packet.shape w₀ i else .fail)
      viewScene N (b+4096*(m+t+1)+4096*(m+1)) := by
  letI := v.crew.cols.numbering
  exact Arrange.protect (Sum.elim g.key o.2) (by rw [g.keyed];rfl) j.right
    (fun u' => Finished.invoke (f:=f) (j:=j) (r:=r) (e:=e) (q:=q) (o:=o)
      (w₀:=w₀) (i:=i) (a:=a) (N:=N) (b:=b) (c:=c) (t:=t)
      v z he x packet u w l₀ u' ha hc hn h)

def postFee (m t : ℕ) := 16384*m+16384*t+65536

@[macro_inline] def more
    (v : Trip e) (z : Blueprint f j c t)
    (he : s.delay+e.size ≤ j.block) (x : Files r c a)
    (packet : PacketView (q:=q) v) (u : Budget.Payment packet.shape)
    (w : EC w₀ c a) (l₀ : EC y c a) (g : Arrangement (entry e q))
    (ha : a ≤ 60) (hc : 131072+64*t ≤ c)
    (hn : c ≤ N) (h : Proceed d e f j c (slots t) N b) :
    GF ((Link.upWith f j r he (extras packet.shape) y).retain.bind
      (W:=Scene.wire (m:=m) (p:=p) d n) fun o =>
       if Function.Injective (finalMap e q o) then
         Link.finish (r.pull .fst) f j he packet.shape (.seq .fst w₀) .snd else .fail)
      viewScene N (b+postFee m t) := by
  refine GF.mono (GF.bind
    ((Rows.upWith v z x he q g u l₀ (by omega) (by omega)).retain.mono hn le_rfl)
    (b':=b+4096*(m+t+1)+4096*(m+1)) ?_) le_rfl (by unfold Rows.fee postFee;omega)
  intro o
  let W := Both A (Both (Mat (Second e q o) (Fin p))
    (Mat (Line m) ↥(Cup.cols (finalMap e q o))))
  exact second (A:=W) (q:=q) (o:=o) v z he (x.pull EC.fst) packet u (EC.fst.seq w)
    (EC.snd.up (by omega)) g (by omega) hc hn h

end Rank2.OnlinePost
