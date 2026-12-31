import PITCost

/-!
# Polynomial closure of the search budgets

The two support limits, all watch lists and both rank parameters are
fixed before m and n. The PBound proofs also supply programs for the
dimension calculations, including powers with fixed exponents.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT
open Algorithm

variable {s d : ℕ} {U : Type} {size M N A H G X : U → ℕ}

theorem poly_limit (b : Budget d) (k : ℕ) (hn : PBound size N) :
    PBound size (fun u => limit b (N u) k) := by
  have w := hn.mul (.const d)
  have z := w.add ((PBound.const (height b k)).mul (w.add (.const 1)))
  exact ((WS.pbound_count b hn).mul z).add z

theorem poly_width (t : Config s d) (hm : PBound size M) (hn : PBound size N) :
    PBound size (fun u => width t (M u) (N u)) := by
  have z := (poly_limit t.single 1 hn).add (poly_limit t.combined (degree s d) hn)
  exact ((z.add ((PBound.const s).mul hm)).add hm).add (.const 1)

theorem poly_reach (b : Budget d) (hm : PBound size M) (hn : PBound size N)
    (hg : PBound size G) : PBound size (fun u => reach b (N u) (G u) (M u)) := by
  have w := (WS.pbound_count b hn).mul (hg.add (.const 1))
  exact hm.mul ((w.add hg).add (.const 2))

theorem poly_startsCost (t : Config s d) (hm : PBound size M) (hn : PBound size N)
    (ha : PBound size A) (hh : PBound size H) (hg : PBound size G) :
    PBound size (fun u => startsCost t (M u) (N u) (A u) (H u) (G u)) := by
  let c := fun k => PBound.const (s := size) k
  have st := poly_stackCost (c d) hm hm hn hh
  have prep := ((c 1).add (((c 3).add st).add (c 1))).add (c 1)
  have phase := poly_phaseCost t.single t.first hm hm hn ha hh hg (poly_reach t.single hm hn hg)
  have loop := (WS.pbound_zeroCost hn).add ((hm.add (c 1)).mul (phase.add (c 2)))
  have base := (prep.add loop).add (c 1)
  exact (c (s+1)).mul (((((c 11).add base).add (c 1)).add (c 1)).add (c 2))

theorem poly_centerCost (t : Config s d) (hm : PBound size M) (hn : PBound size N)
    (ha : PBound size A) (hh : PBound size H) (hg : PBound size G) (hx : PBound size X) :
    PBound size (fun u => centerCost t (M u) (N u) (A u) (H u) (G u) (X u)) := by
  let c := fun k => PBound.const (s := size) k
  have st := ((c 8).add (poly_stackCost (c d) hm hm hn hh)).add (c 1)
  have ev := ((c 11).add (poly_evalCost hm hm hn hh hx)).add (c 1)
  have f := LA.poly_factorHeight hm hm hh
  have e := poly_evalHeight hn hh hx
  have pr := poly_projectCost (c d) hm hm hn f e
  have co := (((st.add ev).add (c 1)).add pr).add (c 1)
  have cs := (c (s+1)).mul (((co.add (c 1)).add (c 1)).add (c 2))
  have z := poly_coreHeight hm hm f e
  have arr := ((((c 6).add cs).add (c 1)).add (poly_joinCost s d hn z)).add (c 1)
  have sat := WS.pbound_saturateCost t.combined t.last hn ha z hg
  have moved := (((arr.add (c 3)).add (c 1)).add sat).add (c 1)
  have sh := (WS.pbound_count t.combined hn).mul (hg.add (c 1))
  exact ((((c 2).add moved).add (c 1)).add (WS.pbound_pointAddCost hn hx sh)).add (c 1)

theorem poly_testCost (s : ℕ) (hm : PBound size M) (hn : PBound size N)
    (hh : PBound size H) (hg : PBound size G) (hx : PBound size X) :
    PBound size (fun u => testCost s (M u) (N u) (H u) (G u) (X u)) := by
  let c := fun k => PBound.const (s := size) k
  have w := (hx.add hg).add (c 1)
  have e := poly_evalHeight hn hh w
  have det := ((hm.add (c 1)).pow 3).mul (e.add (c 1))
  have ev := ((c 11).add (poly_evalCost hm hm hn hh w)).add (c 1)
  have op := (ev.add (Det.poly_detCost hm e)).add (c 1)
  have term := ((((c 7).add op).add hh).add det).add (c 1)
  have th := hh.add det
  have tot := (c (s+1)).mul (((term.add (c 1)).add th).add (c 3))
  have moved := ((c 6).add (WS.pbound_pointAddCost hn hx hg)).add (c 1)
  have sum := ((((c 4).add moved).add (c 1)).add tot).add (c 1)
  have val := sum.add ((c s).mul (th.add (c 1)))
  exact (((val.add (c 1)).add (c 1)).add (c 1)).add (c 1)

theorem poly_searchCost (t : Config s d) (hm : PBound size M) (hn : PBound size N)
    (ha : PBound size A) (hh : PBound size H) (hg : PBound size G) :
    PBound size (fun u => searchCost t (M u) (N u) (A u) (H u) (G u)) := by
  let c := fun k => PBound.const (s := size) k
  have x := poly_reach t.single hm hn hg
  have elem := (((c 18).add hg).add x).add (c 1)
  have entry := (c (s+1)).mul (((elem.add (c 1)).add (hg.add x)).add (c 3))
  have mix := ((c 6).add ((hn.add (c 1)).mul ((entry.add (c 1)).add (c 2)))).add (c 1)
  have y := (c s).mul ((hg.add x).add (c 1))
  have center := poly_centerCost t hm hn ha hh hg y
  have sh := (WS.pbound_count t.combined hn).mul (hg.add (c 1))
  have test := poly_testCost s hm hn hh hg ((y.add sh).add (c 1))
  have scan := WS.pbound_findCost (depth t) hn ha (c 3) test
  have inner := ((scan.add (c 1)).add (c 1)).add (c 1)
  have loc := ((((c 2).add center).add (c 1)).add inner).add (c 1)
  have trial := ((((c 3).add mix).add (c 1)).add loc).add (c 1)
  have walk := WS.pbound_findCost (s+1) (c s) ha (c 3) trial
  have outer := ((walk.add (c 2)).add (c 1)).add (c 1)
  have init := poly_startsCost t hm hn ha hh hg
  exact ((((c 1).add init).add (c 1)).add outer).add (c 1)

end BoundedRank.PIT
