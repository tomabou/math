import GeneralMatching.Step.MoveCode

/-!
辺の判定。外部辺にはスラックの表を使う。内部辺が新たな記録に入る
可能性があるのは元の指定辺だけであり、このとき指定元が共通祖先になる。
-/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {c r z : ℕ → Money}


def keepTest (n : ℕ) (v : Bank) (a : Named) := !fork a || !decide (coin n v a.1 ≤ 0)
def pruneList (n : ℕ) (v : Bank) (l : Listing) := l.filter (keepTest n v)
def compact (n : ℕ) (v : Bank) (l : Listing) : Values :=
  (numbered l).map fun i => (i,firstPrice (coin n v i))

def testEdge (n : ℕ) (top own : Indices) (h s : Bank) (e : GM.Edge) : Bool :=
  let d := coin n h (src e) + coin n h (dst e)
  if externalTest n top e then decide (d = coin n s (number e))
  else
    let a := coin n h (locate n own (number e))
    existsAt n own (number e) && decide (d = a+a)

def found (n : ℕ) (top own : Indices) (h s : Bank) (outer : Indices) (e : GM.Edge) :=
  externalTest n outer e && testEdge n top own h s e

def endpoint (n : ℕ) (outer : Indices) (e : GM.Edge) : Peel.Item :=
  (number e,locate n outer (src e),locate n outer (dst e))

def report (n : ℕ) (top own : Indices) (h s : Bank) (outer : Indices) (w : GM.Edges) :=
  (w.filter (found n top own h s outer)).map (endpoint n outer)

variable {b : ℕ → Money} {x f : ℕ → ℕ} {v : Colors} {q : Movement} {s : Access}
  {top own outer : Indices} {h : Bank}

theorem kept_test (d : Design F G K) (hv : RealizesAt n h F.I z) (hi : i ∈ F.I) :
    keepTest n h (named K i) ↔ i ∈ kept F z := by
  have hf := fork_iff d hi
  simp only [named] at hf
  simp [keepTest,hf,named,ne_eq,hv.coin hi,Tree.mem_branch,hi,Bool.eq_false_iff]

theorem compact_ok (ord : Ordered F K l) (hv : RealizesAt n h F.I z) :
    Catalog F.I (fun i => (i,firstPrice (z i))) (compact n h l) := by
  apply ord.keys.map_eq
  intro i hi
  rw [id_eq,hv.coin hi]

namespace Change
variable (a : Change F G K T c z D f b r x)
include a

theorem pruned (ord : Ordered F K l) (mv : Moved n F z b r q) :
    Ordered a.keep.prune K (pruneList n q.2.2 l) :=
  ord.keep a.keep _ (fun _ hi => kept_test a.toDesign mv.after hi)

theorem internal_equal (hi : i ∈ F.I) (he : e ∈ support K i) :
    F.height (adjust F b r) (G.a e) + F.height (adjust F b r) (G.b e) =
      F.height (adjust F b r) i + F.height (adjust F b r) i ↔
    Tight F G.toEnds c (updated F z b r) e := by
  have owner := a.owner hi he
  have init : charge F G.toEnds z e = c e := a.initial (a.owners.sub hi he)
  rw [Tree.internal_edge _ hi (a.between owner he),add_eq_right,Tight,updated_sum,init,add_eq_left]

theorem testEdge_ok (he : e ∈ G.E) (full : Complete F G.toEnds K T)
    (pt : RealizesAt n top F.I F.top)
    (po : IndexOf n own (links F K) (Parts.owner F.I (support K)))
    (fit : Short n G.E) (ht : RealizesAt n h F.I (F.height (adjust F b r)))
    (pv : Painted n F G c z v) :
    testEdge n top own h v.2 (edgeValue G e) ↔ Tight F G.toEnds c (updated F z b r) e := by
  obtain ⟨ha,hb⟩ := a.ends he
  unfold testEdge
  have out := external_ok a.toDesign pt he
  by_cases ho : External F G.toEnds e
  · have f := pv.slack.coin (mem_outside.mpr ⟨he,ho⟩)
    simp only [if_pos (out.mpr ho)]
    simp only [edgeValue,src,dst,number,ht.coin ha,ht.coin hb,f,decide_eq_true_eq]
    rw [←Tree.outside _ ho,Tight,updated_sum,slack,eq_sub_iff_add_eq',eq_comm]
  · simp only [if_neg (mt out.mp ho)]
    simp only [edgeValue,src,dst,number,ht.coin ha,ht.coin hb,Bool.and_eq_true,
      po.has (fit _ he),decide_eq_true_eq]
    by_cases used : e ∈ links F K
    · obtain ⟨j,hj,hm⟩ := mem_links.mp used
      have hi := F.branch_sub hj
      rw [and_iff_right used,po.get used,a.owners.owner_eq hi hm,ht.coin hi]
      exact a.internal_equal hi hm
    · exact iff_of_false (fun p => used p.1) (fun t => used (full _ (a.before he ho t) ho))

theorem record_ok (full : Complete F G.toEnds K T) (ord : Ordered F K l)
    (tab : Tables n F N t s) (sm : Short n F.I) (fit : Short n G.E)
    (mv : Moved n F z b r q) (pv : Painted n F G c z v)
    (new : RealizesAt n outer a.keep.prune.I a.keep.prune.top)
    (wc : Catalog G.E (edgeValue G) w) :
    Catalog (observe F G c (updated F z b r)).2 (row (upper a.keep.prune G.toEnds))
      (report n s.2.1 (owners n l) (gaps n s.1 l q.2.2 v.1) v.2 outer w) := by
  have h := gaps_ok ord tab.parent sm mv.after pv.price
  have dif : (fun i => updated F z b r i - z i) = adjust F b r := by
    funext i; simp [updated]
  rw [dif] at h
  have recs (e) (he : e ∈ G.E) :
      found n s.2.1 (owners n l) (gaps n s.1 l q.2.2 v.1) v.2 outer (edgeValue G e) ↔
      e ∈ (observe F G c (updated F z b r)).2 := by
    rw [found,Bool.and_eq_true,external_ok (a.restrict a.keep) new he,
      a.testEdge_ok he full tab.top (owners_ok ord a.toDesign fit) fit h pv]
    exact ((mem_record a.keep).trans (and_iff_right he)).symm
  apply (wc.mask (fun _ he => ((mem_record a.keep).mp he).1) recs).map_eq
  intro e he
  obtain ⟨ha,hb⟩ := (a.restrict a.keep).ends (((mem_record a.keep).mp he).1)
  simp only [endpoint,edgeValue,src,dst,number,locate,new.lookup ha,new.lookup hb]; rfl

end Change
end
end GM

