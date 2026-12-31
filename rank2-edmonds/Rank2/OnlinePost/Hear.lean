import Rank2.OnlinePost.Activate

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

namespace Hearing
open Link Screening Activation

variable {w₀ : Code A (Expansion.Columns m p)}
    {l₀ : Code A (Meso.Tables n p m)}
    {i : Code A (Supply e q o)}
    {H : Draft.Shape e.flight.ledger}

/-- Reuse is read at the physical root of the selected component. -/
@[macro_inline] def active (x : Files r c a) (w : EC w₀ c a)
    (u : Budget.Payment H) (hc : a+9 ≤ c) :
    Active (H:=H) (Link.dial H r w₀) c 0 := by
  intro i _ j
  unfold Link.dial Tracks.probes
  if h : u.plan.reuse.get i.val = true then
    rw [ite_eq_left ((u.valid.reuse i).mp h)]
    exact (x.live.atIdx j (by omega)).atIdx () (by omega)
  else
    rw [ite_eq_right (mt (u.valid.reuse i).mpr h)]
    exact ((w.seq EC.snd).atIdx j (by omega)).atIdx () (by omega)

@[macro_inline] def thin
    (v : Trip e) (z : Blueprint f j c t)
    (he : s.delay+e.size ≤ j.block) (x : Files r c a)
    (packet : PacketView (q:=q) v) (u : Budget.Payment packet.shape)
    (w : EC w₀ c a) (y : EC i c a)
    (g : Arrangement (finalMap e q o)) (ha : a ≤ 64) (hc : 131072+64*t ≤ c) :
    FF' (Link.thin r f j he packet.shape w₀ i) Ruling.view c (fee m (slots t)) :=
  session (active x w u (by omega)) (Files.switched v z he x w ha hc)
    (inlet g (y.seq EC.snd) (by omega))
    (by omega) (by omega) v.crew.files.known.layout.valid packet.update.ok.cells
    packet.scan.decoded packet.update.ok.live (Files.display v z he x ha)

@[macro_inline] def wide
    (v : Trip e) (z : Blueprint f j c t)
    (he : s.delay+e.size ≤ j.block) (x : Files r c a)
    (packet : PacketView (q:=q) v)
    (w : EC w₀ c a) (y : EC l₀ c a)
    (ha : a ≤ 64) (hc : 131072+64*t ≤ c) :
    FF' (Link.wide r f j he packet.shape w₀ l₀) Ruling.view c (fee m (slots t)) := by
  let hw : Active (H:=packet.shape) (fun _ => Code.get (Code.seq w₀ .snd)) c 0 :=
    fun _ _ i => ((w.seq EC.snd).atIdx i (by omega)).atIdx () (by omega)
  let hr : Inlet id (Code.get (.seq (.seq l₀ .snd) .snd)) c 0 :=
    fullInlet (fun i j =>
      (((y.seq EC.snd).seq EC.snd).atIdx i (by omega)).atIdx j (by omega))
  exact session hw (Files.switched v z he x w ha hc) hr
    (by omega) (by omega) v.crew.files.known.layout.valid packet.update.ok.cells
    packet.scan.decoded packet.update.ok.live (Files.display v z he x ha)

end Hearing
end Rank2.OnlinePost
