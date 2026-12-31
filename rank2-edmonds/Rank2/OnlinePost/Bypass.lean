import Rank2.OnlinePost.Hear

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

open Link Screening Exterior
variable {w₀ : Code A (Expansion.Columns m p)} {l₀ : Code A (Meso.Tables n p m)}

@[macro_inline] def bypass
    (v : Trip e) (z : Blueprint f j c t)
    (he : s.delay+e.size ≤ j.block) (x : Files r c a)
    (packet : PacketView (q:=q) v) (w : EC w₀ c a) (y : EC l₀ c a)
    (ha : a ≤ 64) (hc : 131072+64*t ≤ c) :
    GF (Link.bypass r f j he packet.shape w₀ l₀) viewScene c (4096*(m+t+1)) := by
  unfold Link.bypass
  refine GF.mono (GF.bind (Hearing.wide v z he x packet w y ha hc)
    (b':=2*a+a+a+5+1+(350*m+360)+1) ?_) le_rfl (by unfold fee slots;omega)
  intro reply
  let h := dock v.crew.files.known.layout.valid v.posted packet reply
  have hv := docked v.crew.files.known.layout.valid v.posted packet reply
  refine GF.charge h (b:=350*m+360) ⟨hv.work,Nat.eq_zero_of_le_zero hv.peak⟩ ?_
  have ok : h.val.view = Rebuild.land packet.shape reply.view := hv.val
  rw [← ok]
  exact GF.send (view:=viewScene) (.inl h.val) (x.repack y w)

@[macro_inline] def skip
    (v : Trip e) (z : Blueprint f j c t)
    (he : s.delay+e.size ≤ j.block) (x : Files r c a)
    (packet : PacketView (q:=q) v) (w : EC w₀ c a)
    (ha : a ≤ 60) (hc : 131072+64*t ≤ c) :
    GF (Link.skip r f j he packet.shape w₀) viewScene c (8192*(m+t+1)) := by
  unfold Link.skip
  exact GF.mono (GF.keep (x.dense v z (by omega))
    (bypass v z he (x.pull EC.fst) packet (EC.fst.seq w) (EC.snd.up (by omega))
      (by omega) hc)) le_rfl (by omega)

end Rank2.OnlinePost
