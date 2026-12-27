import WLMI.ThreadBits.SpineAfter
import WLMI.ThreadBits.PanelPart

/-! # From the single delayed dictionary to a shortest-path query -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM WLMI.Layer WLMI.Gauss WLMI.LV
open WLMI.Twin (tree Value draw)
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.PivotBits.Near (Advance)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n h r l a b j c N k : ℕ} {J : Kit K n h} {M : Motor K n r h l}
    {A : Mat K n (n+n)} {G : Three.Gear n N h k} {P : Spine.Panel K n r}

set_option maxRecDepth 4096
set_option maxHeartbeats 350000

abbrev data (C : Machine K) (n r : ℕ) (i : Fin n) :=
  domainOf (Twin.Proofs.WLMI.Spine.readyCode C.link (r:=r) i)

abbrev opening (C : Machine K) (G : Three.Gear n N h k) (d l : ℕ) :=
  jetDomain (Twin.Proofs.WLMI.Portal.run C.link G d l)

def PortalCost (C : Machine K) (G : Three.Gear n N h k) (l u j : ℕ) :=
  ∀ d (x : Portal.Opening K n d),
    PivotBits.Joint C.g (PartCells x.2.1) u →
    JTrace C j (Portal.run G d l) ((opening C G d l).repr x)

theorem shell (L : Laws C) (x : Data K n r) (i : Fin n)
    (hs : PivotBits.Joint C.g (PivotBits.Near.Stored x.2.2.1.1.1) b) :
    C.safe b (tree (Spine.readyCode (K:=K) (r:=r) i).program)
      ((data C n r i).repr x) := by
  apply C.pair (C.free rfl)
  apply C.pair _ (C.free rfl)
  apply C.seq (C.free (fork (layoutPlain i) rfl))
  apply C.pair _ (C.free rfl)
  apply C.table
  intro u
  apply C.seq (C.free rfl)
  apply row L hs _ u _ r
  · threadOut C; rfl
  · threadOut C

def partFee (C : Machine K) (p b : ℕ) := b+(p+(b+2*(b+C.g.loss+1))+C.g.loss)+C.g.loss

theorem before (L : Laws C) (J : Kit K n h) (x : Data K n r)
    (hs : PivotBits.Joint C.g (PivotBits.Near.Stored x.2.2.1.1.1) b)
    (hl : b ≤ j) (hp : Height.Table C.g (Matrix.of x.2.1.2) a)
    (hq : PortalCost C G l (partFee C a b) j) :
    JTrace C j (Spine.before G J r l) ((data C n r ⟨0,J.pos⟩).repr x) := by
  let i : Fin n := ⟨0,J.pos⟩
  refine JTrace.carry (JTrace.input (Spine.readyCode i) x
    (Twin.Proofs.WLMI.Spine.readyCode C.link i) (C.mono (shell L x i hs) hl)
    (hq _ (Spine.ready i x) ?_))
  exact parts (P:=x.2.1) hp hs i x.2.2.1.2.1.1.2

end WLMI.ThreadBits.SpineChecks
end
