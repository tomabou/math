import GeneralMatching.Restore.Single

/-! 各根の外辺の端点を一つずつ記録する。 -/
namespace GM.Search
open WM
noncomputable section

abbrev Triple := ℕ × ℕ × ℝ
abbrev Files := Trie.T Triple
def info (G : Network) (e : ℕ) : Triple := (G.a e,G.b e,G.w e)
def record (n : ℕ) (w : GM.Edges) : Files := Trie.table n w
def load (n : ℕ) (b : Files) (e : ℕ) : Triple := Trie.lookup n b e (0,0,0)
def Records (n : ℕ) (G : Network) (b : Files) := RealizesAt n b G.E (info G)

variable {n e : ℕ} {G : Network} {b : Files} {w : GM.Edges}
theorem record_ok (h : Catalog G.E (edgeValue G) w) (sm : Peel.Short n G.E) :
    Records n G (record n w) := Catalog.table (f:=info G) h sm
theorem Records.read (h : Records n G b) (he : e ∈ G.E) : load n b e = info G e :=
  RealizesAt.lookup h he _
end
end GM.Search

namespace GM.Restore
open Finset Search Owner WM
noncomputable section
variable {F : Tree} {G : Network} {K : Cycles} {z a b i j k v w e n m : ℕ}
  {r : ℕ → ℕ} {S T : Nodes} {M N X : List ℕ} {q : Tags} {t : Atlas}
  {l : Listing} {y : ℕ → ℝ}

def port (n : ℕ) (h : Indices) (i : ℕ) := Trie.lookup n h i 0
def setPort (n : ℕ) (t : Atlas) (h : Indices) (v : ℕ) :=
  Trie.put n h (owner n t v,v)
def addEdge (n : ℕ) (b : Files) (t : Atlas) (h : Indices) (e : ℕ) :=
  let x := Search.load n b e
  setPort n t (setPort n t h x.1) x.2.1
def touch (n : ℕ) (b : Files) (t : Atlas) (h : Indices) (M : List ℕ) :=
  M.foldl (addEdge n b t) h

def Appointed (n : ℕ) (F : Tree) (G : Network) (M : List ℕ) (h : Indices) :=
  ∀ i ∈ F.R, Holds F G M i (port n h i)

variable {h : Indices} {file : Files}

theorem setPort_ok (d : Design F G K) (sm : Peel.Short n F.I)
    (t' : Stamped n F r t) (hi : i ∈ F.R) (mem : v ∈ G.V) (av : ∃ e ∈ M, G.atVertex e v)
    (has : Holds F G M i (port n h i) ∨ F.top v = i) :
    Holds F G M i (port n (setPort n t h v) i) := by
  have tip := d.leaves.symm ▸ mem
  have hv := F.leaves_sub tip
  rw [setPort,t'.owner sm tip,port,Trie.put]
  simp only [Trie.lookup,Trie.get_set _ _ _ (sm _ (F.roots (Tree.index hv))) (sm _ (F.roots hi))]
  split
  · rename_i eq; exact ⟨eq ▸ Tree.located hv,mem,av⟩
  · exact has.resolve_right (Ne.symm (by assumption))

theorem addEdge_ok (d : Design F G K) (sm : Peel.Short n F.I) (data : Records n G file)
    (t' : Stamped n F r t) (hi : i ∈ F.R) (he : e ∈ G.E) (mem : e ∈ M)
    (has : Holds F G M i (port n h i) ∨ (upper F G.toEnds).atVertex e i) :
    Holds F G M i (port n (addEdge n file t h e) i) := by
  obtain ⟨va,vb⟩ := G.bounds _ he
  rw [addEdge,data.read he]
  refine setPort_ok d sm t' hi vb ⟨e,mem,.inr rfl⟩ ?_
  by_cases e' : F.top (G.b e) = i
  · exact .inr e'
  exact .inl (setPort_ok d sm t' hi va ⟨e,mem,.inl rfl⟩
    (has.imp_right fun a => a.resolve_right e'))

theorem touch_ok (d : Design F G K) (sm : Peel.Short n F.I) (data : Records n G file)
    (t' : Stamped n F r t) (hi : i ∈ F.R) (edges : OnEdges G.E X) (sub : X ⊆ M)
    (has : Holds F G M i (port n h i) ∨ (∃ e ∈ X, (upper F G.toEnds).atVertex e i)) :
    Holds F G M i (port n (touch n file t h X) i) := by
  induction X generalizing h with
  | nil => exact has.resolve_right (by simp)
  | cons e l ih =>
    apply ih (h:=addEdge n file t h e)
      (fun _ hv => edges _ (List.mem_cons_of_mem _ hv))
      (fun _ hv => sub (List.mem_cons_of_mem _ hv))
    have step := addEdge_ok (h:=h) d sm data t' hi (edges e List.mem_cons_self)
      (sub (List.mem_cons_self (a:=e)))
    rcases has with m|⟨x,hx,m⟩
    · exact .inl (step (.inl m))
    rcases List.mem_cons.mp hx with rfl|hx
    · exact .inl (step (.inr m))
    · exact .inr ⟨_,hx,m⟩

theorem appointed (h : Ready F G K M) (sm : Peel.Short n F.I) (data : Records n G file)
    (t' : Stamped n F r t) :
    Appointed n F G M (touch n file t .empty M) := by
  intro i hi
  exact touch_ok h.toDesign sm data t' hi h.edges (List.Subset.refl _) (.inr (h.pairs.mem.mp hi))


theorem appoint_more (ready : Ready F G K M) (sm : Peel.Short n F.I) (data : Records n G file)
    (o : Unfold F 0 z) (t' : Stamped n o.tree r t) (p : Appointed n F G M h)
    (ha : a = o.tree.top (port n h z)) (added : Added F G K z a X) :
    Appointed n o.tree G (X++M) (touch n file t (setPort n t h (port n h z)) X) := by
  have small := sm.sub o.keep.small
  have old := p z o.root
  have sub : M ⊆ X++M := fun _ he => List.mem_append_right _ he
  have d := ready.restrict o.keep
  intro i hi
  refine touch_ok d small data t' hi (fun e he => ready.valid (added.cycle _ he))
    (fun _ he => List.mem_append_left _ he) ?_
  have pre : (Holds o.tree G (X++M) i (port n h i) ∨ o.tree.top (port n h z) = i) →
      Holds o.tree G (X++M) i (port n (setPort n t h (port n h z)) i) :=
    fun has => setPort_ok d small t' hi old.2.1 (old.extend sub).2.2 has
  rw [o.roots] at hi
  rcases mem_union.mp hi with v|v
  · exact .inl (pre (.inl ((p i (mem_erase.mp v).2).extend sub)))
  by_cases eq : i = a
  · exact .inl (pre (.inr (ha.symm.trans eq.symm)))
  exact .inr ((added.matchC o).mem.mp (mem_erase.mpr ⟨eq,v⟩))


end
end GM.Restore

