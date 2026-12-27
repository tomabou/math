import GeneralMatching.Peeling.Code

/-! 条件を通った閉路に、現在未使用の節点番号を割り当てる。 -/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}

abbrev Named := ℕ × Ports
def named (K : Cycles) (i : ℕ) : Named := (i,K i)
def ringV (K : Cycles) (i : ℕ) := pathV (K i)

structure Label (g : Ends) (H N : Nodes) (K : Cycles) : Prop where
  cycle : ∀ i ∈ N, Ring g.joins (ringV K i) (K i)
  vertices : Parts (seen g H) N (ringV K)
  edges : Parts H N (support K)

theorem Catalog.cons {α : Type} {row : ℕ → α} {l : List α}
    (h : Catalog S row l) (hi : i ∉ S) : Catalog (insert i S) row (row i::l) := by
  obtain ⟨s,hs,rfl,rfl⟩ := h.order
  exact ⟨i::s,List.nodup_cons.mpr ⟨fun t => hi (List.mem_toFinset.mpr t),hs⟩,
    List.toFinset_cons,rfl⟩

theorem Catalog.congr {α : Type} {row row' : ℕ → α} {l : List α}
    (h : Catalog S row l) (eq : ∀ i ∈ S, row' i = row i) : Catalog S row' l := by
  obtain ⟨s,hs,rfl,rfl⟩ := h.order
  exact ⟨s,hs,rfl,List.map_congr_left (fun i hi => (eq _ (List.mem_toFinset.mpr hi)).symm)⟩

theorem Parts.insert {D : ℕ → Nodes} (h : Parts S N D) (dn : Disjoint (D i) S) :
    Parts (D i ∪ S) (insert i N) D := by
  rw [←singleton_union]
  exact (Parts.single _ _).union h dn

theorem Peel.Packing.labels (h : Packing g H q) (K : Cycles) (w : List ℕ)
    (nd : w.Nodup) (long : q.length ≤ w.length) :
    ∃ N L, Label g H N L ∧ Catalog N (named L) (w.zip q) ∧
      N ⊆ w.toFinset ∧ ∀ i ∉ N, L i = K i := by
  induction h generalizing w with
  | nil =>
    have part (D : ℕ → Nodes) : Parts ∅ ∅ D := ⟨by simp,by simp⟩
    refine ⟨∅,K,⟨by simp,by simpa [seen] using part (ringV K),part _⟩,?_,empty_subset _,fun _ _ => rfl⟩
    exact ⟨[],by simp,rfl,by simp⟩
  | @cons l q E cyc dis _ ih =>
    cases w with
    | nil => simp at long
    | cons i w =>
      obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨N,L,h,cat,sub,old⟩ := ih w nd (Nat.le_of_succ_le_succ long)
      have ni : i ∉ N := fun t => hn (List.mem_toFinset.mp (sub t))
      let J := Function.update L i l
      have eq (j) (hj : j ∈ N) : J j = L j :=
        Function.update_of_ne (fun e : j = i => ni (e ▸ hj)) ..
      have top : J i = l := Function.update_self ..
      have cv : ringV J i = pathV l := by rw [ringV,top]
      have ce : support J i = pathE l := by rw [support,top]
      have vp := h.vertices.congr (G:=ringV J) fun j hj => by rw [ringV,eq _ hj]; rfl
      have ep := h.edges.congr (G:=support J) fun j hj => by rw [support,eq _ hj]; rfl
      have sc := cat.congr (row':=named J) fun j hj => by rw [named,eq _ hj]; rfl
      refine ⟨insert i N,J,⟨?_,?_,?_⟩,?_,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · rw [cv,top]; exact cyc
        · rw [ringV,eq _ hj]; exact h.cycle _ hj
      · rw [seen_union,ring_seen cyc,←cv]
        exact vp.insert (by rw [cv]; exact dis)
      · rw [←ce]
        exact ep.insert (seen_sep (g:=g) (by rw [ce,ring_seen cyc]; exact dis))
      · have ins := sc.cons ni
        rw [named,top] at ins
        exact ins
      · rw [List.toFinset_cons]; exact insert_subset_insert i sub
      · intro j hj
        obtain ⟨ne,hn⟩ := not_or.mp (mt mem_insert.mpr hj)
        exact (Function.update_of_ne ne ..).trans (old _ hn)

theorem available (p : Packing g H q) (we : Within g F.R H) (odd : F.OddTree)
    (space : F.I ⊆ range n) (big : 2*F.leaves.card ≤ n) :
    q.length ≤ (range n \ F.I).card := by
  rw [card_sdiff_of_subset space,card_range]
  have le := p.independent.card we
  have := odd.total
  have := p.num
  omega

end
end GM
