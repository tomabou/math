import WLMI.ColorHeight.TimePublish
import WLMI.ColorHeight.TimeRound

/-! # An all-tape charge on nonlinear real operands of the long-range solver -/
noncomputable section
namespace WLMI.ThreadBits.Digits.RealTime
open Model LV Height Height.Flow BodyHeight
open Twin (Link tree)
variable {K : Type} [Field K] [DecidableEq K]
    {k q w n d l h N j χ m t a r b z : ℕ} {C : Machine K} {O : Origin K l r}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def fare (n r d m h l j N t a : ℕ) :=
  20+Far.initialCost n r t a+Far.plantFee n d + wholeBill n d m h l j N

variable (Q : Copanel.Select K n r t) (T : Skin.Kit K n r a)
    (W : Menu.Supply n d m h l χ) (G : Three.Gear n N h j)
    (eQ : Twin.Records.WLMI.Copanel.Select C.link Q Q)
    (eT : Twin.Records.WLMI.Skin.Kit C.link T T)
include eQ eT

theorem Keep.digit (L : Laws C) (P : Pull C) (E : PullFalse C) (D : Ledger C k q w) :
    Retains C k q w (fare n r d m h l j N t a) (Far.digit Q T W G) := by
  have hp := pre P D (Far.enter Q T d) (Twin.Proofs.WLMI.Far.enter C.link Q Q eQ T T eT d)
    (rounds W G L P E D)
  intro s x u hx ok
  obtain ⟨v,hv,hh⟩ := hp s x u hx (P.seq ok).1
  unfold Far.digit
  erw [Flow.post]
  exact ⟨v,hv,header_price (Args.snd (Args.snd hh)).fst⟩

theorem far (L : Laws C) (P : Pull C) (E : PullFalse C) (D : Ledger C k q w)
    (hp : 0 < r) (hr : r ≤ m^2)
    (i o : ℕ) (hk : k ≤ b) (hi : i ≤ b) (ho : o ≤ b) (hz : n+n ≤ 2^z)
    (ht : cost q w (priceBill (fare n r d m h l j N t a) i) ≤ b)
    (h : ∀ A : Skin.Pack K n r, O.wide A → ∀ y v,
      JTrace C k (Far.digit Q T W G) ((far_request C n r l).repr (O.s,A,y,v))) :
    SolvedWide C O b z (Far.publish (Far.refiner Q T W G hp hr) i o) :=
  publish (Far.refiner Q T W G hp hr)
    (Twin.Proofs.WLMI.Far.refiner C.link Q Q eQ T T eT W G hp hr) L P D i o hk hi ho hz ht
    (Keep.digit Q T W G eQ eT L P E D) h

end WLMI.ThreadBits.Digits.RealTime
