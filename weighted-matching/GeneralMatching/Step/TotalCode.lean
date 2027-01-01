import GeneralMatching.Step.Total

/-! 外部辺の乗数を読み、P からの量を両向きに加算する。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def deposit : Code ℝ (fun x : ℕ × Reals × ℕ × ℝ =>
    GM.deposit x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let a := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq Trie.P.price
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair
    (a.binary arg.snd.snd.snd .plus)))).seq Trie.P.store

def rising : Code ℝ (fun x : ℕ × Bank × ℕ => GM.rising x.1 x.2.1 x.2.2) :=
  ((coin.pair nilMoney).seq leMoney).unary .negB

abbrev Reading := ℕ × Indices × Bank × Twin.Result

def movementEdge : Code ℝ (fun x : Reading × GM.Edge =>
    GM.movementEdge x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) :=
  let a := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd.fst)).seq locate
  let b := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd.snd.fst)).seq locate
  let e := ((arg.fst.fst.pair arg.fst.snd.snd.fst).pair arg.snd).seq edgeAt
  a.pair (b.pair ((arg.fst.snd.snd.snd.pair e).seq Twin.P.read))

def addLoad : Code ℝ (fun x : (ℕ × Bank) × Reals × Load =>
    GM.addLoad x.1.1 x.1.2 x.2.1 x.2.2) :=
  let n := arg.fst.fst
  let b := arg.fst.snd
  let i := arg.snd.snd.fst
  let j := arg.snd.snd.snd.fst
  let v := arg.snd.snd.snd.snd
  let p := branch ((n.pair (b.pair j)).seq rising) v (atom .zero)
  let q := branch ((n.pair (b.pair i)).seq rising) v (atom .zero)
  let s := (n.pair (arg.snd.fst.pair (i.pair p))).seq deposit
  (n.pair (s.pair (j.pair q))).seq deposit

abbrev SumsIn := ℕ × Indices × Bank × Bank × Twin.Result × GM.Edges

def incoming : Code ℝ (fun x : SumsIn =>
    GM.incoming x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :=
  let a := arg.snd.snd.snd.snd
  let m := ((arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair a.fst))).pair
    a.snd).seq (each movementEdge)
  scan m (atom .empty)
    (((arg.fst.fst.pair arg.fst.snd.snd.snd.fst).pair arg.snd).seq addLoad)

theorem deposit_time (n : ℕ) (s : Reals) (i : ℕ) (v : ℝ) :
    deposit.time (n,s,i,v) ≤ 382*n+210 := by
  have := Trie.P.price_time (W:=ℝ) n s i
  have := Trie.P.store_time n s i (Trie.price n s i + v)
  unfold deposit; scalar_time; omega

theorem rising_time (n : ℕ) (b : Bank) (i : ℕ) : rising.time (n,b,i) ≤ 151*n+140 := by
  have := coin_time n b i
  have := nilMoney_time (n,b,i)
  have := leMoney_time (GM.coin n b i) 0
  unfold rising; scalar_time; omega

theorem movementEdge_time (n : ℕ) (top : Indices) (s : Bank) (a : Twin.Result)
    (hn : a.1.1 = n) (e : GM.Edge) :
    movementEdge.time ((n,top,s,a),e) ≤ 1057*n+1600 := by
  have := locate_time n top e.2.1
  have := locate_time n top e.2.2.1
  have := edgeAt_time n s e
  have := Twin.P.read_time a (GM.edgeAt n s e)
  rw [hn] at this
  unfold movementEdge; scalar_time; omega

theorem addLoad_time (n : ℕ) (b : Bank) (s : Reals) (a : Load) :
    addLoad.time ((n,b),s,a) ≤ 1066*n+850 := by
  have := rising_time n b a.1
  have := rising_time n b a.2.1
  have := deposit_time n s a.1 (if GM.rising n b a.2.1 then a.2.2 else 0)
  have := deposit_time n (GM.deposit n s a.1 (if GM.rising n b a.2.1 then a.2.2 else 0))
    a.2.1 (if GM.rising n b a.1 then a.2.2 else 0)
  unfold addLoad; scalar_time; split_ifs at * <;> omega

theorem incoming_time (n : ℕ) (top : Indices) (s b : Bank) (a : Twin.Result)
    (hn : a.1.1 = n) (w : GM.Edges) :
    incoming.time (n,top,s,b,a,w) ≤ (2123*n+2550)*w.length+80 := by
  have m := each_time movementEdge (n,top,s,a) w (1057*n+1600)
    (fun _ _ => movementEdge_time _ _ _ _ hn _)
  unfold incoming
  apply le_trans (scan_le _ _ _ _ (1066*n+875) ?_)
  · scalar_time; simp only [Nat.add_mul,Nat.mul_assoc,List.length_map] at *; omega
  · intro i _ r
    have := addLoad_time n b r i
    scalar_time; omega


def steadyTest : Code ℝ (fun x : ℕ × ℝ × Bank × Reals × ℕ =>
    GM.steadyTest x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let i := arg.snd.snd.snd.snd
  let a := (arg.fst.pair (arg.snd.snd.fst.pair i)).seq rising
  let v := (arg.fst.pair (arg.snd.snd.snd.fst.pair i)).seq Trie.P.price
  (a.unary .negB).binary
    (((arg.snd.fst.binary arg.snd.fst .plus).binary v .le).unary .negB) .andB

abbrev Proposal := ℕ × ℝ × Access × Reals × Bank × Reals

def proposed : Code ℝ (fun x : Proposal × ℕ =>
    GM.proposed x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2) :=
  let n := arg.fst.fst
  let s := arg.fst.snd.snd.fst
  let b := arg.fst.snd.snd.snd.snd
  let a := (n.pair (b.fst.pair arg.snd)).seq rising
  let w := (n.pair (s.snd.snd.fst.pair arg.snd)).seq Trie.P.price
  let h := (n.pair (s.snd.fst.pair arg.snd)).seq locate
  let z := (n.pair (arg.fst.snd.fst.pair (b.fst.pair (b.snd.pair h)))).seq steadyTest
  let t := (n.pair (arg.fst.snd.snd.snd.fst.pair arg.snd)).seq Trie.P.price
  arg.snd.pair (branch a w (branch z t (atom .zero)))

def proposals : Code ℝ (fun x : Proposal × List ℕ =>
    GM.proposals x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2) :=
  (arg.fst.fst.pair arg).seq (build proposed)

theorem steadyTest_time (n : ℕ) (d : ℝ) (b : Bank) (t : Reals) (i : ℕ) :
    steadyTest.time (n,d,b,t,i) ≤ 302*n+260 := by
  have := rising_time n b i
  have := Trie.P.price_time (W:=ℝ) n t i
  unfold steadyTest; scalar_time; omega

theorem proposed_time (n : ℕ) (d : ℝ) (s : Access) (t : Reals) (b : Bank) (h : Reals) (i : ℕ) :
    proposed.time ((n,d,s,t,b,h),i) ≤ 755*n+650 := by
  have := rising_time n b i
  have := Trie.P.price_time (W:=ℝ) n s.2.2.1 i
  have := Trie.P.price_time (W:=ℝ) n t i
  have := locate_time n s.2.1 i
  have := steadyTest_time n d b h (GM.locate n s.2.1 i)
  unfold proposed; scalar_time; split_ifs <;> omega

theorem proposals_time (n : ℕ) (d : ℝ) (s : Access) (t : Reals) (b : Bank) (h : Reals)
    (v : List ℕ) : proposals.time ((n,d,s,t,b,h),v) ≤ (986*n+815)*v.length+45 := by
  have := build_time proposed n (n,d,s,t,b,h) v (755*n+650) (fun _ _ => proposed_time ..)
  unfold proposals; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

end
end GM.P

