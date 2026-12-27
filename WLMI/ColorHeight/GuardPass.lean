import WLMI.ThreadBits.Origin
import WLMI.ColorHeight.TimeWarm
import WLMI.ColorHeight.DigitCore
import WLMI.ThreadBits.SeatPass
import WLMI.ThreadBits.SurveyRed
import WLMI.ThreadBits.Aspect

/-! # The compact branch, with a bound independent of the size certificate -/
noncomputable section
namespace WLMI.ThreadBits.Digits.Warm
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Flag.Tiers
open Twin (tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u j k g m i s d h N w q o f : ℕ}
    {O : Origin K l r} {F : Sharp} {M : MM.Shapes} {S : MM.Square}
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

def preparation (C : Machine K) (F : Sharp) (n r i b : ℕ) :=
  Seats.prepareFee C (s:=1000) (d:=251) F n r i b + Product.fee C F.rule n (Seats.basisCost C r b)

theorem call (L : Laws C) (P : Pull C) (D : Ledger C k q w) (R : Roots C O i)
    (Q : Copanel.Select K n r t) (T : Skin.Kit K n r a) (B : MM.Product K n n r c)
    (G : Three.Gear n N h m) (J : Spine.Kit K n h) (V : Spine.Motor K n r h l)
    (ht : Wide.Returning C (a:=1000) (d:=251) F T)
    (hq : Seats.Selector C (s:=1000) (d:=251) F Q)
    (hB : Seats.LastMirror C B) (hl : Seats.LastProduct C B (Seats.basisCost C r (heightAt C O i)) k)
    (hf : Seats.prepareFee C (s:=1000) (d:=251) F n r i (heightAt C O i) ≤ k)
    (hs : SpineChecks.Paid C G J V (Seats.basisCost C r (heightAt C O i))
      (Seats.tableauCost C n r i (heightAt C O i)) (SpineChecks.count n) f)
    (he : f ≤ k) (o g : ℕ) (hk : k ≤ b) (ho : o ≤ b) (hg : g ≤ b) (hd : n+n ≤ 2^i)
    {time : ℕ} (hp : JetTicks (Copanel.pass Q T B G J V) time)
    (hc : cost q w (span n time o) ≤ b) :
    SolvedWide C O b i (Copanel.call Q T B G J V o g) := by
  have et := Twin.Proofs.WLMI.Copanel.near C.link Q Q hq.mirror T T ht.mirror B B hB
    G J J hs.hm V V hs.motor.twin
  apply warm_core L P D (Copanel.near Q T B G J V) et o g hk ho hg hd hc
  intro A ha y z
  have hh := R.wide ha
  have hw := Scanning.redCode ht hq A (Wide.sides hh).2
  have ha' : C.safe k (tree (Copanel.redCode Q T).program) ((Wide.pack C n r).repr A) := by
    apply C.mono hw
    apply le_trans _ hf
    unfold Scanning.redPrice Seats.prepareFee Seats.baseFee
    omega
  exact ⟨Seats.pass L ht hq hB hl hf (A,y,z) hh ha' hs he,
    fun u => hp ((A,y,z),u)⟩

theorem last (F : Sharp) (hn : 0 < n) (hr : 0 < r) (hu : n ≤ u^22) (hw : r ≤ u^22)
    (hb : Product.fee C F.rule n b ≤ k) :
    Seats.LastProduct C (Skin.Local.product F hn hr hu hw) b k :=
  fun X Y h => C.mono (Materialize.multiply F hn hr hu hw (X,Y,0) h) hb

end WLMI.ThreadBits.Digits.Warm
