import GeneralMatching.Step.Run

/-! 内部番号は入力中の位置。解を返す時は元の番号と向きのレコードに戻す。 -/
namespace GM
open WM Finset
noncomputable section

def blank : GM.Edge := (0,0,0,0)
def original (w : GM.Edges) (i : ℕ) := w[i]?.getD blank
def renumber (w : GM.Edges) := (sequence w).map fun e => (e.1,e.2.2)
def fetch (n : ℕ) (w : GM.Edges) (M : List ℕ) :=
  let data := Trie.table n (sequence w)
  M.map fun i => Trie.lookup n data i blank

theorem original_eq {i : ℕ} {w : GM.Edges} (hi : i < w.length) : original w i = w[i] := by
  rw [original,List.getElem?_eq_getElem hi]; rfl

theorem numbered_edges (w : GM.Edges) :
    Catalog (range w.length) (fun i => (i,original w i)) (sequence w) :=
  Catalog.sequence rfl fun _ hi => (original_eq hi).symm

def Minimum (G : Network) (M : List ℕ) :=
  Spans G M ∧ ∀ X, Spans G X → PriceOf G M ≤ PriceOf G X

namespace Normal
variable {J : Graph} (h : Normal J) {i n : ℕ} {M X : List ℕ} {Y : GM.Edges}

theorem original_mem (hi : i ∈ range J.m) : original J.edges i ∈ J.edges := by
  rw [original_eq (mem_range.mp hi)]; exact List.getElem_mem _

def net (h : Normal J) : Network where
  a i := src (original J.edges i)
  b i := dst (original J.edges i)
  V := range J.n
  E := range J.m
  w i := wt (original J.edges i)
  bounds := by
    intro i hi
    obtain ⟨a,b⟩ := J.bounds _ (original_mem hi)
    exact ⟨mem_range.mpr a,mem_range.mpr b⟩
  distinct := fun _ hi => (h.sorted _ (original_mem hi)).ne

theorem catalog : Catalog h.net.E (edgeValue h.net) (renumber J.edges) :=
  (numbered_edges J.edges).map (fun e => (e.1,e.2.2))

theorem vertices (M : List ℕ) :
    ends (M.map (original J.edges)) = h.net.vertices M := by
  rw [ends,List.map_map,List.map_map]; rfl

theorem indexed (sub : Y ⊆ J.edges) : ∃ M, OnEdges h.net.E M ∧ M.map (original J.edges) = Y := by
  induction Y with
  | nil => exact ⟨[],by simp [OnEdges],rfl⟩
  | cons e w ih =>
    obtain ⟨he,hw⟩ := List.cons_subset.mp sub
    obtain ⟨i,hi,t⟩ := List.mem_iff_getElem.mp he
    obtain ⟨M,f,rfl⟩ := ih hw
    refine ⟨i::M,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact mem_range.mpr hi
      · exact f _ hj
    · rw [List.map_cons,original_eq hi,t]

theorem translate (span : Spans h.net M) : Perfect J (M.map (original J.edges)) := by
  refine ⟨⟨?_,(h.vertices M).symm ▸ span.once⟩,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact original_mem (span.uses _ hi)
  · intro v hv
    rw [h.vertices,←List.mem_toFinset,span.covers]
    exact mem_range.mpr hv

theorem to_net (p : Perfect J Y) :
    ∃ M, Spans h.net M ∧ M.map (original J.edges) = Y := by
  obtain ⟨M,t,rfl⟩ := h.indexed p.sub
  refine ⟨M,⟨⟨by rw [←h.vertices]; exact p.once,?_⟩,t⟩,rfl⟩
  rw [←h.vertices]
  exact Subset.antisymm p.covered (fun i hi => List.mem_toFinset.mpr (p.cover i (mem_range.mp hi)))

theorem cost (s : Spans h.net M) :
    WM.total wt (M.map (original J.edges)) = PriceOf h.net M := by
  rw [WM.total,List.map_map,PriceOf,List.sum_toFinset _ s.nodup]; rfl

theorem instance_ok : GM.Instance J h.net (renumber J.edges) := by
  obtain ⟨_,p⟩ := h.feasible
  obtain ⟨M,s,_⟩ := h.to_net p
  exact ⟨rfl,rfl,h.catalog,M,s⟩

theorem fetch_ok (fit : J.m ≤ 2^n) (best : Minimum h.net M) :
    Cheapest J (fetch n J.edges M) := by
  have mem := (numbered_edges J.edges).table (Peel.Short.range fit)
  have eq : fetch n J.edges M = M.map (original J.edges) :=
    List.map_congr_left (fun i hi => mem.lookup (best.1.uses _ hi) _)
  rw [eq]
  refine ⟨h.translate best.1,?_⟩
  intro P hp
  obtain ⟨N,hn,rfl⟩ := h.to_net hp
  rw [h.cost best.1,h.cost hn]
  exact best.2 _ hn

end Normal
end
end GM

