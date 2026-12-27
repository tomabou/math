import GeneralMatching.Lift
import WeightedMatching.Parallel.Programs

/-! 一本の無向辺に対する最良のレコードを残す。左右を入れ替えた入力も扱う。 -/

namespace GM
open WM (src dst number wt total)
open WM.Machine (Buffer)
noncomputable section

def orderEdge (e : Edge) : Edge :=
  if decide (src e ≤ dst e) then e else (number e,dst e,src e,wt e)

@[simp] theorem order_number (e : Edge) : number (orderEdge e) = number e := by
  unfold orderEdge; split <;> rfl

@[simp] theorem order_weight (e : Edge) : wt (orderEdge e) = wt e := by
  unfold orderEdge; split <;> rfl

theorem order_ends (M : Edges) : (ends (M.map orderEdge)).Perm (ends M) := by
  induction M with
  | nil => exact .refl _
  | cons e M ih =>
    rw [List.map_cons]
    refine (ends_cons ..).trans (List.Perm.trans ?_ (ends_cons e M).symm)
    rw [orderEdge]
    split
    · exact .cons _ (.cons _ ih)
    · exact (List.Perm.swap _ _ _).trans (.cons _ (.cons _ ih))

def ordered (G : Graph) : Graph where
  n := G.n
  edges := G.edges.map orderEdge
  numbered := by
    rw [List.map_map, List.map_congr_left (f:=number ∘ orderEdge) (g:=number) (fun e _ => order_number e)]
    exact G.numbered
  bounds := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    unfold orderEdge
    split
    · exact G.bounds _ hx
    · exact (G.bounds _ hx).symm

theorem order_total (M : Edges) : total wt (M.map orderEdge) = total wt M := by
  simp only [total,List.map_map,Function.comp_def,order_weight]

variable {G : Graph} {s : WM.Mirror.Originals ℝ} {M : Edges}

theorem order_perfect (h : Perfect G M) : Perfect (ordered G) (M.map orderEdge) := by
  have hm : Matching (ordered G).edges (M.map orderEdge) :=
    ⟨List.map_subset _ h.sub,(order_ends M).nodup_iff.mpr h.once⟩
  exact hm.perfect_iff.mpr (by rw [List.length_map]; exact h.size)

def restore (s : WM.Mirror.Originals ℝ) (M : Edges) := M.map fun e => s (number e)

theorem restore_spec (hs : WM.Mirror.Saved G.split s) (h : Perfect (ordered G) M) :
    Perfect G (restore s M) ∧ total wt (restore s M) = total wt M := by
  have hu (e : Edge) (he : e ∈ M) : s (number e) ∈ G.edges ∧ orderEdge (s (number e)) = e := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (h.sub he)
    rw [order_number,hs _ hx]
    exact ⟨hx,rfl⟩
  have hh : (restore s M).map orderEdge = M := by
    rw [restore,List.map_map]
    exact (List.map_congr_left (g:=id) (fun e he => (hu _ he).2)).trans (List.map_id _)
  have hm : Matching G.edges (restore s M) := by
    refine ⟨?_,(order_ends _).nodup_iff.mp ?_⟩
    · intro e he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      exact (hu x hx).1
    · rw [hh]; exact h.once
  refine ⟨hm.perfect_iff.mpr ?_,?_⟩
  · rw [restore,List.length_map]; exact h.size
  · rw [← order_total,hh]

theorem restored (hs : WM.Mirror.Saved G.split s) (h : Cheapest (ordered G) M) :
    Cheapest G (restore s M) := by
  obtain ⟨hp,he⟩ := restore_spec hs h.1
  refine ⟨hp,fun Y hy => ?_⟩
  rw [he,← order_total Y]
  exact h.2 _ (order_perfect hy)

namespace Parallel

abbrev Bucket := WM.Parallel.Buckets ℝ
def reduce (G : Graph) (s : Bucket) : Graph where
  n := G.n
  edges := (WM.Parallel.graph G.split s).edges
  numbered := (WM.Parallel.graph G.split s).numbered
  bounds := (WM.Parallel.graph G.split s).bounds

variable {b : Bucket}
theorem keeps (hb : WM.Parallel.Minimal G.split b) (hp : Perfect G M) :
    Perfect (reduce G b) (M.map (WM.Parallel.rep G.split b)) := by
  have hm : Matching (reduce G b).edges (M.map (WM.Parallel.rep G.split b)) := by
    refine ⟨(hb.matching hp.toMatching.split).sub,?_⟩
    rw [ends,List.map_map,List.map_map,
      List.map_congr_left (f:=src ∘ WM.Parallel.rep G.split b) (g:=src)
        (fun _ he => (hb.ends (hp.sub he)).1),
      List.map_congr_left (f:=dst ∘ WM.Parallel.rep G.split b) (g:=dst)
        (fun _ he => (hb.ends (hp.sub he)).2)]
    exact hp.once
  exact hm.perfect_iff.mpr (by rw [List.length_map]; exact hp.size)

theorem cheapest (hb : WM.Parallel.Minimal G.split b) (hx : Cheapest (reduce G b) M) :
    Cheapest G M := by
  have hh : (reduce G b).edges ⊆ G.edges := List.filter_sublist.subset
  exact ⟨⟨hx.1.toMatching.weaken hh,hx.1.cover⟩,
    fun P hp => (hx.2 _ (keeps hb hp)).trans (hb.cost hp.sub)⟩

end Parallel

/-- Input to the perfect-matching core. In particular the even empty graph is legal. -/
structure Normal (G : Graph) : Prop where
  sorted : ∀ e ∈ G.edges, src e < dst e
  simple : WM.Simple G.split
  feasible : ∃ X, Perfect G X

theorem Normal.size (h : Normal G) : G.n ≤ 2*G.m ∧ G.m ≤ G.n^2 := by
  obtain ⟨M,hm⟩ := h.feasible
  exact ⟨hm.size.symm.trans_le (Nat.mul_le_mul_left _ hm.toMatching.length_le),
    by rw [pow_two]; exact h.simple.card⟩

namespace Double
open WM.Mirror (Index)
variable {a : Index} {c : Objective}
def winners (G : Graph) (b : Parallel.Bucket) := WM.Parallel.winners G.n G.edges b
def target (c : Objective) (h : Ranked G a) (b : Parallel.Bucket) :=
  let H := ordered (graph c h)
  Parallel.reduce H (winners H b)

theorem normal (c : Objective) (h : Ranked G a) (b : Parallel.Bucket) :
    Normal (target c h b) := by
  have hb := WM.Parallel.winners_minimal (ordered (graph c h)).split b
  obtain ⟨X,hX⟩ := feasible c h
  refine ⟨?_,hb.simple,⟨_,Parallel.keeps hb (order_perfect hX)⟩⟩
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
  have hn := (h.legal (c:=c) hx).2.2
  simp only [orderEdge,decide_eq_true_eq]
  split
  · exact lt_of_le_of_ne (by assumption) hn
  · exact lt_of_not_ge (by assumption)

theorem target_size (c : Objective) (h : Ranked G a) (b : Parallel.Bucket) :
    (target c h b).n ≤ 2*G.n ∧ (target c h b).m ≤ 4*G.m := by
  refine ⟨(sizes c h).1,?_⟩
  have ht : (target c h b).m ≤ ((graph c h).edges.map orderEdge).length :=
    List.length_filter_le _ _
  rw [List.length_map] at ht
  exact ht.trans (sizes c h).2

theorem target_best (h : Ranked G a) {b : Parallel.Bucket}
    {o : WM.Mirror.Originals ℝ} (ho : WM.Mirror.Saved (graph c h).split o)
    (hs : WM.Mirror.Saved G.split s) (hx : Cheapest (target c h b) M) :
    Best G.edges (score c) (WM.Mirror.project 0 s (restore o M)) :=
  optimal h hs (restored ho (Parallel.cheapest
    (WM.Parallel.winners_minimal (ordered (graph c h)).split b) hx))

end Double
end
end GM
