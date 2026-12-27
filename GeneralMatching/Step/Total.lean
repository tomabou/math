import GeneralMatching.Step.EdgeCode

/-!
P から入る乗数の総量。外部辺の両端に一度ずつ加算し、容量に
比例する回数の反復を避ける。
-/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {c r z : ℕ → Money}


def deposit (n : ℕ) (s : Reals) (i : ℕ) (a : ℝ) :=
  Trie.put n s (i,Trie.price n s i + a)
def rising (n : ℕ) (b : Bank) (i : ℕ) := !decide (coin n b i ≤ 0)

abbrev Load := ℕ × ℕ × ℝ

def movementEdge (n : ℕ) (top : Indices) (h : Bank) (a : Twin.Result) (e : GM.Edge) : Load :=
  (locate n top (src e),locate n top (dst e),Twin.read a (edgeAt n h e))

def addLoad (n : ℕ) (b : Bank) (s : Reals) (a : Load) :=
  let v := deposit n s a.1 (if rising n b a.2.1 then a.2.2 else 0)
  deposit n v a.2.1 (if rising n b a.1 then a.2.2 else 0)

def incoming (n : ℕ) (top : Indices) (h b : Bank) (a : Twin.Result) (w : GM.Edges) : Reals :=
  (w.map (movementEdge n top h a)).foldl (addLoad n b) .empty

def contribution (n : ℕ) (b : Bank) (i : ℕ) (a : Load) :=
  (if a.1 = i ∧ rising n b a.2.1 then a.2.2 else 0) +
  (if a.2.1 = i ∧ rising n b a.1 then a.2.2 else 0)

variable {p : Indices} {b : ℕ → Money} {x : ℕ → ℕ} {v : Colors} {q : Movement} {a : Twin.Result}

theorem deposit_at (s : Reals) (u : ℝ) (hi : i < 2^n) (hj : j < 2^n) :
    Trie.price n (deposit n s j u) i =
      Trie.price n s i + (if j = i then u else 0) := by
  by_cases eq : j = i
  · subst j; simp [deposit,Trie.put,Trie.price,Trie.lookup]
  · simp [deposit,Trie.put,Trie.price,Trie.lookup,Trie.get_set_ne _ _ _ hj hi (Ne.symm eq),eq]

theorem addLoad_at (s : Reals) (b : Bank) (a : Load) (hi : i < 2^n)
    (ha : a.1 < 2^n ∧ a.2.1 < 2^n) :
    Trie.price n (addLoad n b s a) i = Trie.price n s i + contribution n b i a := by
  simp only [addLoad,deposit_at _ _ hi ha.2,deposit_at _ _ hi ha.1,
    contribution,ite_and,add_assoc]

theorem load_sum (b : Bank) (w : List Load) (hi : i < 2^n)
    (ok : ∀ a ∈ w, a.1 < 2^n ∧ a.2.1 < 2^n) :
    Trie.price n (w.foldl (addLoad n b) .empty) i = (w.map (contribution n b i)).sum := by
  induction w using List.reverseRecOn with
  | nil => simp [Trie.price,Trie.lookup]
  | append_singleton l a ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append,List.map_singleton,
      List.sum_append,List.sum_singleton,addLoad_at _ _ _ hi (ok a (by simp)),
      ih (fun _ hb => ok _ (List.mem_append_left _ hb))]

theorem Moved.rising (h : Moved n F z b r q) (hi : i ∈ F.I) :
    GM.rising n q.1 i ↔ i ∈ upSet F b := by
  by_cases hr : i ∈ F.R <;>
    simp [GM.rising,h.raise.coin hi,slice,hr,Bool.eq_false_iff]

theorem Moved.incoming (h : Moved n F z b r q) (d : Design F G K) (sm : Short n F.I)
    (top : RealizesAt n p F.I F.top) (col : Painted n F G c z v)
    (wc : Catalog (outsideSet F G) (edgeValue G) w)
    (read : ∀ e ∈ outsideSet F G,
      Twin.read a (edgeRow G.toEnds (slack F G.toEnds c z) e) = (x e:ℝ))
    (hi : i ∈ F.R) :
    Trie.price n (GM.incoming n p v.2 q.1 a w) i = (fromP F G b x i:ℝ) := by
  have cat := wc.map (movementEdge n p v.2 a)
  have ok (m) (hm : m ∈ w.map (movementEdge n p v.2 a)) :
      m.1 < 2^n ∧ m.2.1 < 2^n := by
    obtain ⟨e,he,rfl⟩ := cat.mem.mp hm
    obtain ⟨ha,hb⟩ := d.ends (mem_outside.mp he).1
    simp only [movementEdge,edgeValue,src,dst,locate,top.lookup ha,top.lookup hb]
    exact ⟨sm _ (F.roots (Tree.index ha)),sm _ (F.roots (Tree.index hb))⟩
  rw [GM.incoming,load_sum _ _ (sm _ (F.roots hi)) ok,cat.sum,fromP,flow,traffic,
    sum_filter,sum_darts,Nat.cast_sum]
  apply sum_congr rfl
  intro e he
  obtain ⟨ha,hb⟩ := d.ends (mem_outside.mp he).1
  have eq (j) (hj : j ∈ F.I) : F.top j = i ↔ j ∈ F.D i :=
    ⟨fun t => t ▸ Tree.located hj,Tree.top_eq hi⟩
  simp only [movementEdge,col.edge he,read e he]
  simp only [contribution,edgeValue,src,dst,locate,
    top.lookup ha,top.lookup hb,eq _ ha,eq _ hb,h.rising (F.roots (Tree.index ha)),
    h.rising (F.roots (Tree.index hb)),Ends.tail,Ends.head,Bool.false_eq_true,if_true,if_false,
    mass,side_iff (up_sub ..) ha,side_iff (up_sub ..) hb,Nat.cast_add,Nat.cast_ite,Nat.cast_zero]


def steadyTest (n : ℕ) (L : ℝ) (rise : Bank) (flow : Reals) (i : ℕ) :=
  (!rising n rise i) && !decide (L+L ≤ Trie.price n flow i)

def proposed (n : ℕ) (L : ℝ) (s : Access) (old : Reals) (rise : Bank) (flow : Reals)
    (i : ℕ) : ℕ × ℝ :=
  (i, if rising n rise i then Trie.price n s.2.2.1 i
      else if steadyTest n L rise flow (locate n s.2.1 i) then Trie.price n old i else 0)

def proposals (n : ℕ) (D : ℝ) (s : Access) (old : Reals) (rise : Bank) (flow : Reals)
    (v : List ℕ) :=
  build n v (proposed n D s old rise flow)

variable {h old : Reals} {s : Access}

theorem Moved.steadyTest (g : Moved n F z b r q) (hi : i ∈ F.R)
    (value : Trie.price n h i = (fromP F G b x i:ℝ)) :
    GM.steadyTest n D q.1 h i ↔ i ∈ still F G D b x := by
  have le : (D:ℝ)+D ≤ Trie.price n h i ↔ 2*D ≤ fromP F G b x i := by
    rw [value,two_mul,←Nat.cast_add,Nat.cast_le]
  simp only [GM.steadyTest,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    g.rising (F.roots hi),decide_eq_true_eq,le,mem_still,hi,true_and,mem_downSet]
  tauto

theorem Moved.proposals (g : Moved n F z b r q) (sm : Short n F.I) (tab : Tables n F N t s)
    (prior : MarksAt n old t) (value : ∀ i ∈ F.R, Trie.price n h i = (fromP F G b x i:ℝ))
    {S : Nodes} {l : List ℕ} (cs : Catalog S id l) (sub : S ⊆ F.I) (D : ℕ) :
    RealizesAt n (GM.proposals n D s old q.1 h l) S
      (fun i => (offers F G N D t x b i:ℝ)) := by
  apply cs.build (sm.sub sub)
  intro i hi
  have ha := sub hi
  have hr := Tree.index ha
  simp only [proposed,id_eq,g.rising ha,tab.weight ha,tab.locate ha,
    g.steadyTest hr (value _ hr),prior i (sm _ ha),offers,tentative,Nat.cast_ite,Nat.cast_zero]

end
end GM

