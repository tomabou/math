import GMP.SpanCheck.Front
import GMP.Screen.Exact

/-!
# Exact scalar cost of each spanning test

The first sum counts the four parent walks just before each offer,
including rejected offers. The second counts the walks against the
final forest. Both describe states of the actual execution. The program
does no extra work to collect these statistics.
-/

namespace GMP.SpanCheck

open GMP.Screen GMP.Execution GMP.Reduction.ArrayCode

/-- The first i increasing-order offers, excluding initialization. -/
def forwardPrefix (x : GMP.Input) (m i : ℕ) : Cost.Run Greedy.Working :=
  Cost.loop i (Greedy.offer x.2) ((Greedy.start x.1).1,Array.replicate m false)

/-- Agreement with the scalar loop at each intermediate label. -/
theorem forward_prefix (x : GMP.Input) (m i : ℕ) :
    Cost.loop i (fun j y => run (offer (.snd (.fst .arg))) (j,y))
      ((x,m),(Greedy.start x.1).1,Array.replicate m false) =
    keep (x,m) (forwardPrefix x m i) := by
  simp only [offer_run,ReadView.run]
  exact carry_loop (fun i (z : Screen.Context) => Greedy.offer z.1.2 i) i (x,m) _

def forwardDepth (x : GMP.Input) (m i : ℕ) :=
  ∑ j ∈ Finset.range i,
    pairDepth (forwardPrefix x m j).1.1.1 x.1 (readPair x.2 j).1

def trialDepth (up : Bool) (x : GMP.Input) (m : ℕ) :=
  if up then forwardDepth x m m else Screen.totalDepth x m m

/-- Each occurrence is visited, even after an earlier failed comparison. -/
def frozenDepth (x : GMP.Input) (a : Array ℕ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, pairDepth a x.1 (readPair x.2 j).1

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

private theorem forward_next (x : GMP.Input) (m i : ℕ) :
    forwardPrefix x m (i+1) =
      let w := forwardPrefix x m i
      let z := Greedy.offer x.2 i w.1
      (z.1,w.2+z.2+2) := by
  simp only [forwardPrefix,Cost.loop_succ]

private theorem forward_depth_next {i : ℕ} (hi : i < m) :
    forwardDepth (GMP.encode G) m (i+1) = forwardDepth (GMP.encode G) m i +
      pairDepth (forwardPrefix (GMP.encode G) m i).1.1.1 n (raw G ⟨i,hi⟩) := by
  have read : readPair (GMP.encode G).2 i = (raw G ⟨i,hi⟩,18) := readPair_eq G ⟨i,hi⟩
  rw [forwardDepth,Finset.sum_range_succ,read]
  rfl

private theorem add_offer {a b i q r d t : ℕ} (u : a = 1+84*i+31*q+7*d)
    (v : b+31*q = 82+7*t+31*r) :
    a+b+2 = 1+84*(i+1)+31*r+7*(d+t) := by omega

theorem forward_running (i : ℕ) (hi : i ≤ m) :
    let w := forwardPrefix (GMP.encode G) m i
    Greedy.Snapshot G (Greedy.through G i) w.1 ∧
      w.2 = 1+84*i+31*(Greedy.through G i).card+7*forwardDepth (GMP.encode G) m i := by
  induction i with
  | zero =>
    refine ⟨Greedy.initial G,?_⟩
    simp only [show Greedy.through G 0 = ∅ from rfl,Finset.card_empty,
      forwardDepth,Finset.range_zero,Finset.sum_empty]
    rfl
  | succ i ih =>
    obtain ⟨prior,price⟩ := ih (by omega)
    let p : Fin m := ⟨i,hi⟩
    have fresh : p ∉ Greedy.through G i :=
      fun hp => Nat.lt_irrefl i (Greedy.through_lt G (by omega) p hp)
    have next := (prior.offer fresh).1
    have charge := offer_cost prior fresh
    have sum := add_offer price charge
    simp only [forward_next,Greedy.through_step G hi,forward_depth_next G hi]
    exact ⟨next,sum⟩

private theorem decreasing_price :
    let x := GMP.encode G
    let w := run (select false) x
    w.2 = 14+10*n+91*m+31*(decode m w.1.2.2).card+7*Screen.totalDepth x m m := by
  obtain ⟨J,val,price⟩ := Screen.scan_price G
  have same : (run (select false) (GMP.encode G)).2 = (run Screen.scan (GMP.encode G)).2 := by
    simp only [select,Screen.scan,run_bind,run_output,Cost.bind,Bool.false_eq_true,ite_false]
  rw [descending_scan] at val
  simp only [same,price,(Prod.mk.inj val).2,decode_mask]

private theorem increasing_price :
    let x := GMP.encode G
    let w := run (select true) x
    w.2 = 14+10*n+87*m+31*(decode m w.1.2.2).card+7*forwardDepth x m m := by
  obtain ⟨⟨bits,_⟩,price⟩ := forward_running G m le_rfl
  have size : numPairs (GMP.encode G).2 = (m,3) := numPairs_encode G
  have hn : (GMP.encode G).1 = n := rfl
  simp only [select,ite_true,run_bind,pairs_run,size,Cost.bind,ascending_run,keep,
    Greedy.scan,Cost.alloc,hn]
  simp only [forwardPrefix,hn] at bits price
  rw [bits,decode_mask,price,init_price]
  omega

theorem select_price (up : Bool) :
    let x := GMP.encode G
    let w := run (select up) x
    w.2 = 14+10*n+(if up then 87 else 91)*m+31*(decode m w.1.2.2).card+
      7*trialDepth up x m := by
  cases up
  · exact decreasing_price G
  exact increasing_price G

variable {G} {c : Greedy.Color n} {d : Cells} {J : Finset (Fin m)}

private theorem visit_raw (d : Cells) (p : Fin m) (a : Array Bool) (b : Bool) :
    let w : Forest := ((GMP.encode G,m),d,a)
    (run visit (p.val,w,b)).2 = 18 + ((Greedy.locate d.1 (raw G p)).2 + (7+0+1)+1)+1 := by
  simp only [visit,run_bind,val_input,ReadView.run,labels_run,readPair_eq,run_pipe,
    locate_run,keep,Cost.bind,run_value,Cost.ret]
  rfl

theorem visit_price (h : Greedy.Valid c d) (p : Fin m) (a : Array Bool) (b : Bool) :
    let w : Forest := ((GMP.encode G,m),d,a)
    (run visit (p.val,w,b)).2 = 66+7*pairDepth d.1 n (raw G p) := by
  dsimp only
  rw [visit_raw (G:=G) d p a b,raw,locate_cost h]
  omega

private theorem add_visit {a b i d t : ℕ} (u : a = 1+68*i+7*d) (v : b = 66+7*t) :
    a+b+2 = 1+68*(i+1)+7*(d+t) := by omega

/-- Price of the complete second scan, including its final guard. -/
theorem inspect_price (w : Forest) (env : w.1 = (GMP.encode G,m))
    (h : Greedy.Snapshot G J w.2) :
    (run inspectAll w).2 = 1+68*m+7*frozenDepth (GMP.encode G) w.2.1.1 m := by
  obtain ⟨⟨_,_⟩,d,a⟩ := w
  cases env
  obtain ⟨_,c,s⟩ := h
  let w : Forest := ((GMP.encode G,m),d,a)
  let step := fun i (z : Cursor) => run visit (i,z)
  have partial_sum (i : ℕ) (hi : i ≤ m) :
      let z := Cost.loop i step (w,true)
      z.1.1 = w ∧ z.2 = 1+68*i+7*frozenDepth (GMP.encode G) d.1 i := by
    induction i with
    | zero =>
      simp only [Cost.loop_zero,frozenDepth,Finset.range_zero,Finset.sum_empty]
      exact ⟨trivial,rfl⟩
    | succ i ih =>
      obtain ⟨same,price⟩ := ih (by omega)
      let p : Fin m := ⟨i,hi⟩
      let b := (Cost.loop i step (w,true)).1.2
      have state : (Cost.loop i step (w,true)).1 = (w,b) := Prod.ext same rfl
      have read : readPair (GMP.encode G).2 i = (raw G p,18) := readPair_eq G p
      simp only [Cost.loop_succ,state]
      refine ⟨(visit_spec (G:=G) s.valid p a b).1,?_⟩
      rw [frozenDepth,Finset.sum_range_succ,read]
      have v := visit_price (G:=G) s.valid p a b
      exact add_visit price v
  simp only [inspectAll,run_input,run_loop,ReadView.run,Transfer.run,flag]
  exact (partial_sum m le_rfl).2

private theorem combine (up : Bool) (n m q d t a b : ℕ)
    (first : a = 14+10*n+(if up then 87 else 91)*m+31*q+7*d)
    (last : b = 1+68*m+7*t) :
    a+b+1+2 = 18+10*n+(if up then 155 else 159)*m+31*q+7*(d+t) := by
  cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true] at first ⊢ <;> omega

/-- The tentative mask supplies q on either outcome. The price includes
the caller's assignment and branch. Reversing the label order requires
two further arithmetic operations and their assignments per offer. -/
theorem exact_price (up : Bool) (G : Instance (Fin n) (Fin m)) :
    let x := GMP.encode G
    let z := (front up).eval x
    let q := (decode m z.1.1.2).card
    let parents := (run (select up) x).1.2.1.1
    z.2.length + 2 = 18+10*n+(if up then 155 else 159)*m+31*q+
      7*(trialDepth up x m+frozenDepth x parents m) := by
  obtain ⟨env,⟨J,snap⟩,_⟩ := select_spec G up
  have same := (inspect_spec _ env snap).1
  change (run (front up) (GMP.encode G)).2 + 2 =
    18+10*n+(if up then 155 else 159)*m+31*(decode m (run (front up) (GMP.encode G)).1.1.2).card+
    7*(trialDepth up (GMP.encode G) m+
      frozenDepth (GMP.encode G) (run (select up) (GMP.encode G)).1.2.1.1 m)
  simp only [front,run_output,run_pipe,Transfer.run,Cost.bind,same]
  exact combine up _ _ _ _ _ _ _ (select_price G up) (inspect_price _ env snap)

/-- The same statistic for a valid flat endpoint array. -/
theorem raw_price (up : Bool) {a : Array ℕ} (h : Endpoints.Valid n m a) :
    let x : GMP.Input := (n,a)
    let z := (front up).eval x
    let q := (decode m z.1.1.2).card
    let parents := (run (select up) x).1.2.1.1
    z.2.length + 2 = 18+10*n+(if up then 155 else 159)*m+31*q+
      7*(trialDepth up x m+frozenDepth x parents m) := by
  have p := exact_price up (Endpoints.graph h)
  rw [Endpoints.roundtrip h] at p
  exact p

end GMP.SpanCheck
