import WLMI.ThreadBits.TilePortion
import WLMI.ColorHeight.MachineCheck

/-! # The complete press program on a rack and a row of node handles -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace WLMI.ThreadBits.TileChecks
open WLMI.History WLMI.Height WLMI.Model WLMI.Chase WLMI.Ordering
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b l j m r w h u χ : ℕ} {x : V} {B : Panel.Pack K n d k}
    {α : Weave.Good K l} {J : Bands.Rack K n h}


theorem stride (L : Laws C) {X : Type} (hu : u ≤ 2^j) {a : Twin.Tree}
    (ha : plain a) (x : V) :
    C.safe j (.seq (.pair a (tree (Build.natural (K:=K) (X:=X) u).program)) (.atom .nmul)) x := by
  apply C.seq (C.pair (C.free ha) (C.free rfl))
  apply L.nat_times
  right
  simp only [Build.natural,Build.seq,Build.atom,Twin.tree,Twin.instruction,C.out_seq,C.out_pair]
  rw [C.out_atom (o:=.index (u+1) u) rfl,C.out_atom (o:=.val (u+1)) rfl]
  exact hu

theorem parts (L : Laws C) (hn : 0 < n) (W : Bands.Tile K l d k m u χ)
    (ht : Twin.Records.WLMI.Bands.Tile C.link W W)
    (lo M : ℕ) (hu : u ≤ 2^j)
    (h₁ : Mixed.Ready C α (price C d k b) j W.first)
    (h₂ : Mixed.Ready C α (price C d k b) j W.second)
    (z : Bands.Block K n d k l m) (hx : z.1 = α.val) (hv : Joint C.g (Values z.2.1.box) b) :
    C.safe j (tree (Bands.partsCode hn W lo M).program) ((block C hn d k l m).repr z) := by
  apply C.table
  intro i
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq _ (C.free rfl)
    apply C.pair (C.free rfl)
    exact stride L (X:=Bands.Block K n d k l m × Fin M) hu rfl _
  · simp only [Build.nadd,Build.pair,Build.seq,Build.atom,tree,Twin.instruction,
      C.out_pair,C.out_seq,C.out_fst,Value.fst]
    rw [C.out_atom (o:=.nadd) rfl]
    exact portion hn W ht h₁ h₂ (z,_) hx hv

theorem device (L : Laws C) (hm : Twin.Records.WLMI.Bands.Rack C.link J J) (hn : 0 < n)
    (W : Bands.Tile K l d k m u χ) (ht : Twin.Records.WLMI.Bands.Tile C.link W W)
    (lo M : ℕ) (hu : u ≤ 2^j)
    (h₁ : Mixed.Ready C α (price C d k b) j W.first)
    (h₂ : Mixed.Ready C α (price C d k b) j W.second)
    (x : Bands.Deck J d k l) (f : Fin m → Node n) (hx : x.1 = α.val)
    (hv : Joint C.g (Values x.2.1.box) b) :
    C.safe j (tree (Bands.device J hn W lo M).code.program)
      ((domainOf (Twin.Proofs.WLMI.Bands.repackCode C.link J J hm)).repr (x,f)) := by
  apply C.seq (C.free rfl)
  erw [C.repr (p:=Bands.repackCode J) (Twin.Proofs.WLMI.Bands.repackCode C.link J J hm) (x,f)]
  apply C.seq _ (C.free rfl)
  exact C.pair (C.free rfl) (parts L hn W ht lo M hu h₁ h₂ (Bands.repack J (x,f)) hx hv)

end WLMI.ThreadBits.TileChecks
