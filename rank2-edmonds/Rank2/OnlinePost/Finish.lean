import Rank2.OnlinePost.Hear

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

open Link Screening Exterior
variable {w₀ : Code A (Expansion.Columns m p)} {i : Code A (Supply e q o)}

@[macro_inline] def invoke
    (he : s.delay+e.size ≤ j.block) (q o : Thin.Choice (Fin p))
    (h : Proceed d e f j c a N b) (y : Ending A e d n q o)
    (u : Conditions f j he y c a) :
    GF (y.ref.settle f j he y.D y.w y.supply) viewScene N b :=
  Guard.call (P:=fun z : Ending A e d n q o => Conditions f j he z c a →
    GF (z.ref.settle f j he z.D z.w z.supply) viewScene N b)
    (h A he q o) y u

/-- The packet provides a logical proof of the loyalty guard for
every actual terminal screen, even on otherwise invalid sources. -/
@[macro_inline] def finish
    (v : Trip e) (z : Blueprint f j c t)
    (he : s.delay+e.size ≤ j.block) (x : Files r c a)
    (packet : PacketView (q:=q) v) (u : Budget.Payment packet.shape)
    (w : EC w₀ c a) (y : EC i c a)
    (g : Arrangement (finalMap e q o)) (ha : a ≤ 64) (hc : 131072+64*t ≤ c)
    (hn : c ≤ N) (h : Proceed d e f j c (slots t) N b) :
    GF (Link.finish r f j he packet.shape w₀ i) viewScene N (b+4096*(m+t+1)) := by
  rw [Link.finish,dite_eq_left packet.loyal]
  refine GF.mono (GF.bind ((Hearing.thin v z he x packet u w y g ha hc).mono hn le_rfl)
    (b':=b+(350*m+360)+1) ?_) le_rfl (by unfold fee slots;omega)
  intro reply
  let h₀ := dock v.crew.files.known.layout.valid v.posted packet reply
  have hv := docked v.crew.files.known.layout.valid v.posted packet reply
  refine GF.charge h₀ (b:=350*m+360) ⟨hv.work,Nat.eq_zero_of_le_zero hv.peak⟩ ?_
  have ht : a ≤ slots t := by unfold slots;omega
  exact invoke he q o h ⟨r,⟨packet.shape,reply.view,packet.loyal⟩,w₀,i⟩
    ⟨x.old.mono le_rfl ht,x.parcel.up ht,w.up ht,y.up ht,Files.switched v z he x w ha hc,
      packet.scan.frames.val,packet.scan.decoded,u,h₀.val,hv.val⟩

end Rank2.OnlinePost
