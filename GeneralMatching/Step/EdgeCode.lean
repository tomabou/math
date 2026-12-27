import GeneralMatching.Step.Edges

/-! 節点と辺の判定・列挙の費用。比較は成分別に課金する。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def keepTest : Code ℝ (fun x : (ℕ × Bank) × Named => GM.keepTest x.1.1 x.1.2 x.2) :=
  let y := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd.fst)).seq coin
  ((arg.snd.seq fork).unary .negB).binary
    (((y.pair nilMoney).seq leMoney).unary .negB) .orB

def pruneList : Code ℝ (fun x : (ℕ × Bank) × Listing => GM.pruneList x.1.1 x.1.2 x.2) :=
  selectRows keepTest

def primary : Code ℝ (fun x : (ℕ × Bank) × ℕ =>
    (x.2,firstPrice (GM.coin x.1.1 x.1.2 x.2))) :=
  arg.snd.pair (((arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq coin).seq firstMoney)

def compact : Code ℝ (fun x : (ℕ × Bank) × Listing => GM.compact x.1.1 x.1.2 x.2) :=
  (arg.fst.pair (arg.snd.seq numbered)).seq (each primary)

abbrev Conditions := ℕ × Indices × Indices × Bank × Bank
def testEdge : Code ℝ (fun x : Conditions × GM.Edge =>
    GM.testEdge x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) :=
  let n := arg.fst.fst
  let i := arg.snd.fst
  let h := arg.fst.snd.snd.snd.fst
  let p := n.pair (arg.fst.snd.snd.fst.pair i)
  let t := ((n.pair arg.fst.snd.fst).pair arg.snd).seq externalTest
  let l := (n.pair (h.pair arg.snd.snd.fst)).seq coin
  let r := (n.pair (h.pair arg.snd.snd.snd.fst)).seq coin
  let d := (l.pair r).seq addMoney
  let s := (n.pair (arg.fst.snd.snd.snd.snd.pair i)).seq coin
  let a := (n.pair (h.pair (p.seq locate))).seq coin
  branch t ((d.pair s).seq eqMoney)
    ((p.seq existsAt).binary ((d.pair ((a.pair a).seq addMoney)).seq eqMoney) .andB)

abbrev Thresholds := Conditions × Indices
def found : Code ℝ (fun x : Thresholds × GM.Edge =>
    GM.found x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2 x.1.2 x.2) :=
  (((arg.fst.fst.fst.pair arg.fst.snd).pair arg.snd).seq externalTest).binary
    ((arg.fst.fst.pair arg.snd).seq testEdge) .andB

def endpoint : Code ℝ (fun x : (ℕ × Indices) × GM.Edge => GM.endpoint x.1.1 x.1.2 x.2) :=
  let l := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd.fst)).seq locate
  let r := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd.snd.fst)).seq locate
  arg.snd.fst.pair (l.pair r)

def report : Code ℝ (fun x : Thresholds × GM.Edges =>
    GM.report x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2 x.1.2 x.2) :=
  ((arg.fst.fst.fst.pair arg.fst.snd).pair (selectRows found)).seq (each endpoint)

theorem keepTest_time (n : ℕ) (v : Bank) (a : Named) : keepTest.time ((n,v),a) ≤ 151*n+190 := by
  have := coin_time n v a.1
  have := fork_time a
  have := nilMoney_time ((n,v),a)
  have := leMoney_time (GM.coin n v a.1) 0
  unfold keepTest; scalar_time; omega

theorem pruneList_time (n : ℕ) (v : Bank) (l : Listing) :
    pruneList.time ((n,v),l) ≤ (151*n+252)*l.length+10 :=
  selectRows_time _ _ _ _ (fun _ _ => keepTest_time ..)

theorem primary_time (n : ℕ) (v : Bank) (i : ℕ) : primary.time ((n,v),i) ≤ 151*n+95 := by
  have := coin_time n v i
  have := firstMoney_time (GM.coin n v i)
  unfold primary; scalar_time; omega

theorem compact_time (n : ℕ) (v : Bank) (l : Listing) :
    compact.time ((n,v),l) ≤ (151*n+200)*l.length+35 := by
  have := numbered_time l
  have := each_time primary (n,v) (GM.numbered l) (151*n+95) (fun _ _ => primary_time ..)
  unfold compact; scalar_time
  simp only [GM.numbered,List.length_map,Nat.add_mul] at *
  omega

theorem testEdge_time (n : ℕ) (p o : Indices) (h s : Bank) (e : GM.Edge) :
    testEdge.time ((n,p,o,h,s),e) ≤ 1359*n+1100 := by
  have := externalTest_time n p e
  have := coin_time n h e.2.1
  have := coin_time n h e.2.2.1
  have := addMoney_time (GM.coin n h e.2.1) (GM.coin n h e.2.2.1)
  let d := GM.coin n h e.2.1 + GM.coin n h e.2.2.1
  have := coin_time n s e.1
  have := existsAt_time n o e.1
  have := locate_time n o e.1
  have := coin_time n h (GM.locate n o e.1)
  let a := GM.coin n h (GM.locate n o e.1)
  have := addMoney_time a a
  have := eqMoney_time d (GM.coin n s e.1)
  have := eqMoney_time d (a+a)
  unfold testEdge; scalar_time
  simp only [a,d] at *
  split <;> omega

theorem found_time (n : ℕ) (p o : Indices) (h s : Bank) (outer : Indices) (e : GM.Edge) :
    found.time (((n,p,o,h,s),outer),e) ≤ 1661*n+1320 := by
  have := externalTest_time n outer e
  have := testEdge_time n p o h s e
  unfold found; scalar_time; omega

theorem endpoint_time (n : ℕ) (o : Indices) (e : GM.Edge) :
    endpoint.time ((n,o),e) ≤ 302*n+175 := by
  have := locate_time n o e.2.1
  have := locate_time n o e.2.2.1
  unfold endpoint; scalar_time; omega

theorem report_time (n : ℕ) (p o : Indices) (h s : Bank) (outer : Indices) (w : GM.Edges) :
    report.time (((n,p,o,h,s),outer),w) ≤ (1963*n+1620)*w.length+45 := by
  have := selectRows_time found ((n,p,o,h,s),outer) w (1661*n+1320)
    (fun _ _ => found_time ..)
  have := (each_time endpoint (n,outer) (w.filter fun e => GM.found n p o h s outer e)
    (302*n+175) (fun _ _ => endpoint_time ..)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (List.length_filter_le ..)) _)
  unfold report; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

end
end GM.P

