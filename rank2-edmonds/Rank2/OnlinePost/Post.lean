import Rank2.OnlinePost.Second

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
variable {y : Code A (Top e q)} {w₀ : Code A (Expansion.Columns m p)}

@[macro_inline] def admit (A : Wire)
    (v : Trip e) (z : Blueprint f j c t) (packet : PacketView (q:=q) v) :
    FF' (A:=A) (Meter.admitted packet.shape j.block)
      (Budget.label packet.shape) c (Budget.cost m+16+1) := by
  rw [← z.hblock]
  exact (Budget.admitted v.crew.origin v.crew.files.known.layout v.changed
    packet.scan.frames.val packet.scan.decoded v.size z.block v.acquired).play

@[macro_inline] def byPayment {α : Type}
    {P : Option α → Flow A (Scene.wire (m:=m) (p:=p) d n)}
    (w : Option α) (skip : Unit → GF (P none) viewScene c b)
    (use : ∀ t, GF (P (some t)) viewScene c b) :
    GF (P w) viewScene c b where
  run h x :=
    match w with
    | none => (skip ()).run h x
    | some i => (use i).run h x
  ok := by
    intro K _ _ N h x y hx
    cases w with
    | none => exact (skip ()).ok h hx
    | some i => exact (use i).ok h hx
  same := by
    intro K _ _ h g x
    cases w with
    | none => exact (skip ()).same h g x
    | some i => exact (use i).same h g x

def scanFee (m t : ℕ) := (Budget.cost m+16+1) + postFee m t + 1

@[macro_inline] def post
    (v : Trip e) (z : Blueprint f j c t)
    (he : s.delay+e.size ≤ j.block) (x : Files r c a)
    (packet : PacketView (q:=q) v)
    (w : EC w₀ c a) (l₀ : EC y c a) (g : Arrangement (entry e q))
    (ha : a ≤ 60) (hc : 131072+64*t ≤ c)
    (hn : c ≤ N) (h : Proceed d e f j c (slots t) N b) :
    GF (Link.post r f j he packet.shape w₀ y)
      viewScene N (b+scanFee m t) := by
  unfold Link.post
  refine GF.mono (GF.bind ((admit A v z packet).mono hn le_rfl)
    (b':=b+postFee m t) ?_) le_rfl (by unfold scanFee;omega)
  intro i
  refine Eq.mp ?_ (byPayment (b:=b+postFee m t) (c:=N) (P:=fun p₀ =>
    match Budget.label packet.shape p₀ with
    | some U => (Link.upWith f j r he U y).retain.bind
      (W:=Scene.wire (m:=m) (p:=p) d n) fun o =>
        if Function.Injective (finalMap e q o) then
          Link.finish (r.pull .fst) f j he packet.shape (.seq .fst w₀) .snd else .fail
    | none => Link.skip r f j he packet.shape w₀)
    i (fun _ => ?_) (fun u => ?_))
  · cases i <;> rfl
  · exact (skip v z he x packet w ha hc).mono hn (by unfold postFee;omega)
  · exact more v z he x packet u w l₀ g ha hc hn h

end Rank2.OnlinePost
