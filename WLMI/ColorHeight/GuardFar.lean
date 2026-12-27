import WLMI.ColorHeight.TimeFar
import WLMI.ColorHeight.GuardRound
import WLMI.ThreadBits.SeatFar
import WLMI.ThreadBits.SurveySelect
import WLMI.ThreadBits.Origin
import WLMI.Recursion.LongLevel

/-! # Long-range digits from the epoch, selector and portal certificates -/
noncomputable section
namespace WLMI.ThreadBits.Digits.LongRun
open History Height LV Model WLMI.Gauss WLMI.PivotBits.Wide
open WLMI.Skin WLMI.Flag WLMI.Flag.Tiers
open Twin (tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u j k g m i s d h N w q o f J H B D : ℕ}
    {α : Weave.Good K l} {A : Panel.Base K n d}
    {F : Sharp} {Z : Spine.Supply} {M : MM.Shapes} {S : MM.Square}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def base (C : Machine K) (n r i b : ℕ) := Seats.spaceCost C n r i b

theorem visit (L : Laws C) (R : Scanning.RunsPair C)
    (Q : Copanel.Select K n r t) (T : Skin.Kit K n r a)
    (W : Menu.Supply n d m h l c) (G : Three.Gear n N h k)
    (ht : Wide.Returning C (a:=1000) (d:=251) F T)
    (hq : Seats.Selector C (s:=1000) (d:=251) F Q)
    (x : Far.Request K n r l) (hx : x.1 = α.val) (ha : PackOK C.g i b x.2.1)
    (hf : Seats.prepareFee C (s:=1000) (d:=251) F n r i b ≤ j)
    (hp : partBill C n d (base C n r i b) + Scanning.portalCost N h k ≤ j)
    (hr : ∀ A : Panel.Base K n d, PivotBits.Joint C.g (BaseCells A) (base C n r i b) →
      Ready C α A W j) :
    JTrace C j (Far.digit Q T W G) ((far_request C n r l).repr x) := by
  obtain ⟨hc,hb,hs⟩ := Seats.runEnter ht hq d x ha
  refine JTrace.exit Far.exitCode (JTrace.input (Far.enter Q T d) x
    (Twin.Proofs.WLMI.Far.enter C.link Q Q hq.mirror T T ht.mirror d) (C.mono hc hf) ?_) rfl
  exact rounds W G L R hb hp (hr _ hb)
    (Rounds.store x.1 x.2.2.2 (Copanel.setUp Q T x.2) (Far.primer Q T d x.2) (r+r))
    ⟨hx,fresh_saved hs⟩ (Rounds.moves m)

def room (n r : ℕ) := Menu.space (Long.buffer r) (Rapid.depth (n+n))

def bill (F : Sharp) (n r l : ℕ) :=
  RealTime.fare n r (room n r) (Long.buffer r) (Rapid.depth (n+n)) l (Rapid.bins (n+n))
    (Rapid.length (n+n)) (Skin.baseTime (Skin.Local.low F r) (n+r) r)
    (Skin.baseTime (Skin.Local.low F r) n r)

def portalBill (C : Machine K) (n r i b : ℕ) :=
  partBill C n (room n r) (base C n r i b) +
    Scanning.portalCost (Rapid.length (n+n)) (Rapid.depth (n+n)) (Rapid.bins (n+n))

theorem far {O : Origin K (samples H) r}
    (L : Laws C) (R : Scanning.RunsPair C) (P : Pull C) (E : PullFalse C)
    (V : Ledger C k q w) (U : Roots C O i)
    (p : Long.Rates F Z M S H B) (e : Long.Region n r u J H)
    (X : Menu.Stock (samples H) H (H^D)) (hs : Flag.Distinct O.s)
    (ho : ¬ Skin.Local.close n r) (hd : d ≤ 100) (v : ℕ)
    (hf : Seats.prepareFee C (s:=1000) (d:=251) F n r i (heightAt C O i) ≤ k)
    (hp : portalBill C n r i (heightAt C O i) ≤ k)
    (hr : ∀ A : Panel.Base K n (room n r),
      PivotBits.Joint C.g (BaseCells A) (base C n r i (heightAt C O i)) →
      Ready C ⟨O.s,hs⟩ A (e.supply X ho) k)
    (hk : k ≤ b) (hj : Tiers.digits H ≤ b) (hg : (Long.plan J H d).margin ≤ b)
    (hn : n+n ≤ 2^i)
    (hc : cost q w (RealTime.priceBill (bill F n r (samples H)) (Tiers.digits H)) ≤ b) :
    SolvedWide C O b i ((p.far e X ho hd v).program (world K)) := by
  let Q := Skin.Local.nearSelect (K:=K) F e.hr e.pos
  let T := Skin.Local.nearKit (K:=K) F e.hr n
  let W := e.supply X ho
  let G := Three.gear e.pos
  have ht := Wide.nearReturning C L F e.hr n
  have hq := Scanning.select C L F e.hr e.pos
  apply RealTime.far Q T W G hq.mirror ht.mirror L P E V e.hr (Long.capacity r)
    _ _ hk hj hg hn hc
  intro A ha y z
  exact visit L R Q T W G ht hq (O.s,A,y,z) rfl (U.wide ha) hf hp hr

end WLMI.ThreadBits.Digits.LongRun
