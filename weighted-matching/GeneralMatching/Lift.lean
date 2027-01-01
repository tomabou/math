import GeneralMatching.Double

/-! 二重化前後のマッチングの対応。補集合を作るのは存在証明の中だけ。 -/

namespace GM
open WM (src dst number wt total)
open WM.Mirror (Index rank Originals original originals Saved stored tag project select)
noncomputable section

theorem ends_append (M P : Edges) : (ends (M++P)).Perm (ends M ++ ends P) := by
  simp only [ends,List.map_append,List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc ..)

theorem Matching.append {E M P : Edges} (hm : Matching E M) (hp : Matching E P)
    (hd : ∀ v ∈ ends M, v ∉ ends P) : Matching E (M++P) := by
  refine ⟨fun _ he => (List.mem_append.mp he).elim (fun h => hm.sub h) (fun h => hp.sub h),
    (ends_append _ _).nodup_iff.mpr (List.nodup_append.mpr ⟨hm.once,hp.once,?_⟩)⟩
  rintro v hv w hw rfl
  exact hd v hv hw

@[simp] theorem total_append (w : Edge → ℝ) (M P : Edges) :
    total w (M++P) = total w M + total w P := by simp [total]

namespace Double
variable {G : Graph} {c : Objective} {a : Index} {E M X : Edges} {k i : ℕ} {e : Edge}

def used (a : Index) (M : Edges) := (ends M).map (rank a.2)
def extra (a : Index) (M : Edges) :=
  (List.range a.1).filter (fun i => decide (i ∉ used a M))
def lift (c : Objective) (a : Index) (M : Edges) : Edges :=
  M.map (copy c a 0) ++ M.map (copy c a 1) ++ (extra a M).map link

theorem links_mem {L : List ℕ} :
    i ∈ ends (L.map link) ↔ ∃ j ∈ L, i = 2*j ∨ i = 2*j+1 := by
  simp only [mem_ends,List.map_map,List.mem_map]
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨j,hj,.inl rfl⟩
    · exact ⟨j,hj,.inr rfl⟩
  · rintro ⟨j,hj,rfl|rfl⟩
    · exact .inl ⟨j,hj,rfl⟩
    · exact .inr ⟨j,hj,rfl⟩

theorem links_match (c : Objective) (h : Ranked G a) (M : Edges) :
    Matching (graph c h).edges ((extra a M).map link) := by
  have hn : (extra a M).Nodup := List.nodup_range.filter _
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact pack_mem.mpr (.inr (.inr ⟨j,List.mem_range.mp (List.mem_filter.mp hj).1,rfl⟩))
  · rw [ends,List.map_map,List.map_map,List.nodup_append]
    refine ⟨hn.map_on ?_,hn.map_on ?_,?_⟩
    · intro x _ y _ he
      change 2*x = 2*y at he
      omega
    · intro x _ y _ he
      change 2*x+1 = 2*y+1 at he
      omega
    · intro x hx y hy he
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      change 2*u = 2*v+1 at he
      omega

theorem lift_mem :
    i ∈ ends (lift c a M) ↔
      (∃ j ∈ used a M, i = 2*j ∨ i = 2*j+1) ∨
      ∃ j ∈ extra a M, i = 2*j ∨ i = 2*j+1 := by
  rw [lift,(ends_append ..).mem_iff,List.mem_append,links_mem,(ends_append ..).mem_iff,
    List.mem_append,ends_copy,ends_copy]
  apply or_congr_left
  simp only [used,List.mem_map,label,Nat.add_zero]
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨_,⟨j,hj,rfl⟩,.inl rfl⟩
    · exact ⟨_,⟨j,hj,rfl⟩,.inr rfl⟩
  · rintro ⟨j,⟨u,hu,rfl⟩,rfl|rfl⟩
    · exact .inl ⟨u,hu,rfl⟩
    · exact .inr ⟨u,hu,rfl⟩

theorem lift_perfect (c : Objective) (h : Ranked G a) (hm : Matching G.edges M) :
    Perfect (graph c h) (lift c a M) := by
  constructor
  · refine Matching.append ?_ (links_match c h M) ?_
    · apply Matching.append (copy_match h c hm (.inl rfl)) (copy_match h c hm (.inr rfl))
      intro i hi hi'
      rw [ends_copy] at hi hi'
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨y,_,he⟩ := List.mem_map.mp hi'
      unfold label at he
      omega
    · intro i hi hi'
      obtain ⟨j,hj,he⟩ := links_mem.mp hi'
      have hn := of_decide_eq_true (List.mem_filter.mp hj).2
      rw [(ends_append ..).mem_iff,List.mem_append,ends_copy,ends_copy] at hi
      apply hn
      rcases hi with hi|hi <;> obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi <;>
        exact List.mem_map.mpr ⟨x,hx,by unfold label at he; omega⟩
  · intro i hi
    change i < 2*a.1 at hi
    apply lift_mem.mpr
    by_cases hx : i/2 ∈ used a M
    · exact .inl ⟨i/2,hx,by omega⟩
    · exact .inr ⟨i/2,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true hx⟩,
        by omega⟩

theorem feasible (c : Objective) (h : Ranked G a) :
    ∃ X, Perfect (graph c h) X := ⟨_,lift_perfect c h (Matching.nil _)⟩

theorem lift_cost (c : Objective) (a : Index) (M : Edges) :
    total wt (lift c a M) = -total (score c) M - total (score c) M := by
  have hc (k : ℕ) : total wt (M.map (copy c a k)) = -total (score c) M := by
    induction M with
    | nil => simp [total]
    | cons e M ih =>
      change 0-score c e+total wt (M.map (copy c a k)) = -(score c e+total (score c) M)
      rw [ih]
      abel
  have hl (l : List ℕ) : total wt (l.map link) = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih => exact (zero_add _).trans ih
  rw [lift,total_append,total_append,hc,hc,hl,add_zero,sub_eq_add_neg]

variable {s : Originals ℝ}

theorem read_copy (hs : Saved G.split s) (he : e ∈ G.edges)
    (hk : k ≤ 1) : original s (copy c a k e) = e := by
  change s ((4*number e+k)/4) = e
  rw [show (4*number e+k)/4=number e by omega]
  exact hs e he

theorem selected (hs : Saved G.split s) (hk : k ≤ 1) (he : e ∈ pack c a G.edges)
    (ht : select k e) : original s e ∈ G.edges ∧ copy c a k (original s e) = e := by
  have ht' : tag e = k := of_decide_eq_true ht
  rcases pack_mem.mp he with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨i,_,rfl⟩
  · rw [tag_copy _ _ _ (by decide)] at ht'
    rw [← ht',read_copy hs (clean_spec.mp hx).1 (by decide)]
    exact ⟨(clean_spec.mp hx).1,rfl⟩
  · rw [tag_copy _ _ _ (by decide)] at ht'
    rw [← ht',read_copy hs (clean_spec.mp hx).1 (by decide)]
    exact ⟨(clean_spec.mp hx).1,rfl⟩
  · rw [tag_link] at ht'
    omega

theorem projects (hs : Saved G.split s) (hk : k ≤ 1)
    (hx : Matching (pack c a G.edges) X) : Matching G.edges (project k s X) := by
  have hr (e : Edge) (he : e ∈ X.filter (select k)) :=
    selected hs hk (hx.sub (List.mem_filter.mp he).1) (List.mem_filter.mp he).2
  have eq : (project k s X).map (copy c a k) = X.filter (select k) := by
    rw [project,List.map_map]
    exact (List.map_congr_left (g:=id) fun e he => (hr _ he).2).trans (List.map_id _)
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact (hr x hx).1
  · apply List.Nodup.of_map (label a k)
    rw [← ends_copy _ c,eq]
    exact (hx.filter _).once

theorem projected_cost (hs : Saved G.split s) (hx : X ⊆ pack c a G.edges) :
    total wt X = -total (score c) (project 0 s X) - total (score c) (project 1 s X) := by
  induction X with
  | nil => simp [total,project]
  | cons e X ih =>
    obtain ⟨he,hx⟩ := List.cons_subset.mp hx
    change wt e + total wt X = _
    rw [ih hx]
    rcases pack_mem.mp he with ⟨x,hclean,rfl⟩ | ⟨x,hclean,rfl⟩ | ⟨i,_,rfl⟩
    · have he := read_copy (c:=c) (a:=a) (k:=0) hs (clean_spec.mp hclean).1 (by decide)
      simp only [project,List.filter_cons,select,tag_copy _ _ _ (show 0 ≤ 1 by decide),
        decide_true, if_true, show decide (0=1) = false by decide,Bool.false_eq_true,if_false,
        List.map_cons,he,total,List.sum_cons]
      change (0-score c x) + _ = _
      abel
    · have he := read_copy (c:=c) (a:=a) (k:=1) hs (clean_spec.mp hclean).1 (by decide)
      simp only [project,List.filter_cons,select,tag_copy _ _ _ (show 1 ≤ 1 by decide),
        decide_true, if_true, show decide (1=0) = false by decide,Bool.false_eq_true,if_false,
        List.map_cons,he,total,List.sum_cons]
      change (0-score c x) + _ = _
      abel
    · simp only [project,List.filter_cons,select,tag_link,show decide (2=0) = false by decide,
        show decide (2=1) = false by decide,Bool.false_eq_true,if_false]
      exact zero_add _

theorem optimal (h : Ranked G a) (hs : Saved G.split s) (hx : Cheapest (graph c h) X) :
    Best G.edges (score c) (project 0 s X) := by
  have hm : Matching (pack c a G.edges) X := hx.1.toMatching
  have hc := projected_cost hs hm.sub
  have hb (P : Edges) (hp : Matching G.edges P) :
      total wt X ≤ -total (score c) P - total (score c) P := by
    rw [← lift_cost c a]
    exact hx.2 _ (lift_perfect c h hp)
  refine ⟨projects hs (by decide) hm,fun P hp => ?_⟩
  linarith only [hc,hb P hp,hb _ (projects hs (k:=1) (by decide) hm)]

end Double
end
end GM
