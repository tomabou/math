import Rank2.OnlinePost.Rows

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
namespace Rows

def fee (t : ℕ) := t+40960

@[macro_inline] def counted (v : Trip e) (z : Blueprint f j c t) (q : Thin.Choice (Fin p)) :
    Decidable (Fintype.card s.J ≤ 8*j.block ∧ Fintype.card (First e q) ≤ 8*j.block) := by
  have h := OnlineRename.size v.crew.cols
  have h' : Fintype.card (First e q) = v.crew.cols.numbering.size + q.1 := by
    rw [Fintype.card_sum,Fintype.card_fin,h]
  rw [← z.hblock,h',← h]
  exact inferInstance

@[macro_inline] def up
    (v : Trip e) (z : Blueprint f j c t) (x : Files r c a)
    (he : s.delay+e.size ≤ j.block) (hc : 131072 ≤ c) (ha : a ≤ 64) :
    FF (Link.up f j r he) c (fee t) := by
  refine FF'.pad (a:=1+32768+2+(t+4096+64+1)+1) ?_ (by unfold fee; omega)
  unfold Link.up
  refine FF'.bind (first v z x (by omega)).retain ?_
  intro q
  refine FF'.charge (.step () 64) (b:=64) ⟨le_rfl,rfl⟩ (a:=t+4096) ?_
  dsimp only [id]
  cases counted v z q with
  | isTrue h =>
    rw [dite_eq_left h]
    let w := OnlineCache.firstRowsEC (r:=r) z v.crew.depth v.size v.crew.held v.acquired
      he q h.1 h.2 (source v) x.parcel x.old.right (by omega)
    exact (FF'.send (view:=id) q (EC.snd.pair (EC.fst.seq w))).pad (by omega)
  | isFalse h =>
    rw [dite_eq_right h]
    exact FF'.fail.pad (by omega)

variable {H : Draft.Shape e.flight.ledger} {y : Code A (Top e q)}

@[macro_inline] def upWith
    (v : Trip e) (z : Blueprint f j c t) (x : Files r c a)
    (he : s.delay+e.size ≤ j.block)
    (q : Thin.Choice (Fin p)) (g : Arrangement (entry e q))
    (u : Budget.Payment H) {y : Code A (Top e q)} (w : EC y c a)
    (hc : 131072 ≤ c) (ha : a ≤ 64) :
    FF (Link.upWith f j r he (extras H) y) c (fee t) := by
  rw [upWith_required]
  refine FF'.pad (a:=1+32768+2+(t+4096)+1) ?_ (by unfold fee; omega)
  unfold Link.upMore
  refine FF'.bind (second v z x q g u w (by omega)).retain ?_
  intro i
  let h := OnlineCache.moreEC (r:=r) z v.crew.depth v.size v.crew.held v.acquired
    he q i (source v) x.parcel w (by omega)
  exact (FF'.send (view:=id) i (EC.snd.pair (EC.fst.seq h))).pad (by omega)

end Rows
end Rank2.OnlinePost
