import WLMI.ThreadBits.TilePrice

/-! # The two generated products in a single tile, with the actual intermediate array -/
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


abbrev block (C : Machine K) (hn : 0 < n) (d k l m : ℕ) :=
  domainOf (Twin.Proofs.WLMI.Bands.inputsCode (d:=d) (k:=k) (l:=l) (m:=m) C.link hn)

abbrev place (C : Machine K) (hn : 0 < n) (d k l m : ℕ) :=
  Twin.pair (block C hn d k l m) (Twin.same (A:=ℕ))

theorem first (hn : 0 < n) (W : Bands.Tile K l d k m u χ)
    (h₁ : Mixed.Ready C α (price C d k b) j W.first)
    (z : Bands.Place K n d k l m) (hx : z.1.1 = α.val) (hv : Joint C.g (Values z.1.2.1.box) b) :
    C.safe j (tree (Bands.firstCode hn W).program) ((place C hn d k l m).repr z) := by
  apply C.seq (C.free rfl)
  simp only [Bands.sliceC]
  threadOut C
  erw [C.repr (p:=Bands.inputsCode hn) (Twin.Proofs.WLMI.Bands.inputsCode C.link hn) z.1]
  erw [C.repr (p:=Bands.sliceCode u) (Twin.Proofs.WLMI.Bands.sliceCode C.link u)
    (z.1.2.1.box.2.P,z.1.2.1.sorting,z.2)]
  erw [C.repr (p:=Panel.transCode) (Twin.Proofs.WLMI.Panel.transCode C.link)
    (Bands.slice z.1.2.1.box.2.P z.1.2.1.sorting z.2 u)]
  have hm := input_le C d k b
  exact (show C.safe j (tree W.first.code.program)
    (.prod ((Shape.letters C l).repr z.1.1) (.prod (C.matrix (Bands.inputs hn z.1))
      (C.matrix (Panel.trans (Bands.slice z.1.2.1.box.2.P z.1.2.1.sorting z.2 u))))) from by
    rw [hx]
    exact h₁ _ _ (raise (inputs hn z.1 hv) hm)
      (raise (Panels.transpose (tile (Panels.P hv) _ _ _)) hm))

theorem portion (hn : 0 < n) (W : Bands.Tile K l d k m u χ)
    (ht : Twin.Records.WLMI.Bands.Tile C.link W W)
    (h₁ : Mixed.Ready C α (price C d k b) j W.first)
    (h₂ : Mixed.Ready C α (price C d k b) j W.second)
    (z : Bands.Place K n d k l m) (hx : z.1.1 = α.val) (hv : Joint C.g (Values z.1.2.1.box) b) :
    C.safe j (tree (Bands.portionCode hn W).program) ((place C hn d k l m).repr z) := by
  apply C.seq
  · exact C.pair (C.free rfl) (C.pair (first hn W h₁ z hx hv) (C.free rfl))
  · simp only [Bands.sliceC]
    threadOut C
    erw [C.repr (p:=Bands.firstCode hn W) (Twin.Proofs.WLMI.Bands.firstCode C.link hn W W ht) z]
    erw [C.repr (p:=Bands.sliceCode u) (Twin.Proofs.WLMI.Bands.sliceCode C.link u)
      (z.1.2.1.box.2.Q,z.1.2.1.sorting,z.2)]
    change C.safe j (tree W.second.code.program)
      (.prod ((Shape.letters C l).repr z.1.1) (.prod (C.matrix (Bands.first hn W z))
        (C.matrix (Bands.slice z.1.2.1.box.2.Q z.1.2.1.sorting z.2 u))))
    rw [hx]
    exact h₂ _ _ (firstHeight hn W z hx hv)
      (raise (tile (Panels.Q hv) _ _ _) (input_le C d k b))

end WLMI.ThreadBits.TileChecks
