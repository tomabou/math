import GeneralMatching.Data.IndexCode

/-! 未使用番号の確保。縮約後、記録中の内部辺はすべて指定辺である。 -/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}

variable {k : ℕ} {l r : Listing}

def freeNames (n k : ℕ) (l : Listing) (q : List Ports) : Listing :=
  (slots n k (bag n (numbered l))).zip q

theorem assign_names (s : Split g n T z A B H) (we : Within g F.R T)
    (x : Ordered F K l) (odd : F.OddTree) (space : F.I ⊆ range k)
    (big : 2*F.leaves.card ≤ k) (sm : k ≤ 2^n) :
    ∃ N L, Layout F g T N L n z A B H ∧ Catalog N (named L) (freeNames n k l z.2) ∧
      N ⊆ range k ∧ ∀ i ∉ N, L i = K i := by
  have c := (x.keys.bag ((Short.range sm).sub space)).slots sm
  have t := available s.pure (fun e he => we e (s.sub he)) odd space big
  obtain ⟨N,L,lab,cat,sub,old⟩ :=
    s.pure.labels K _ c.indices.1 (t.trans_eq c.length.symm)
  rw [c.indices.2] at sub
  exact ⟨N,L,⟨s,we,Disjoint.mono_left sub disjoint_sdiff.symm,lab⟩,cat,
    sub.trans sdiff_subset,old⟩

def Complete (F : Tree) (g : Ends) (K : Cycles) (S : Nodes) :=
  ∀ e ∈ S, ¬External F g e → e ∈ links F K

namespace Layout
variable (h : Layout F (upper F G.toEnds) T N L n z A B H)
include h

theorem ordered (x : Ordered F K l) (c : Catalog N (named L) r) (old : ∀ i ∉ N, L i = K i) :
    Ordered h.fold.grow L (r++l) :=
  x.grow _ (h.fresh.symm ▸ c) (h.contract old).old

theorem space (sub : F.I ⊆ range k) (fit : N ⊆ range k) : h.fold.grow.I ⊆ range k := by
  exact union_subset sub (union_subset (sdiff_subset.trans (F.roots.trans sub)) fit)

theorem previous : h.fold.grow.branch \ N = F.branch := by
  rw [h.fold.branch,h.fresh,union_sdiff_right]
  exact sdiff_eq_self_of_disjoint (Disjoint.mono_left F.branch_sub h.new.symm)

theorem collapse (he : e ∈ T) (ext : External F G.toEnds e)
    (a : h.fold.group ((upper F G.toEnds).a e) = h.fold.group ((upper F G.toEnds).b e)) :
    e ∈ H := by
  by_contra no
  obtain ⟨x,y⟩ := h.within e he
  rcases h.split.guard _ (mem_sdiff.mpr ⟨he,no⟩) with ha|hb
  · rw [h.left_group ha] at a
    exact ext (a.trans (h.preimage y (a ▸ ha)))
  · rw [h.left_group hb] at a
    exact ext ((h.preimage x (a.symm ▸ hb)).symm.trans a)

theorem complete (f : Frame F G K T) (old : ∀ i ∉ N, L i = K i) :
    Complete h.fold.grow G.toEnds L (used F K T) := by
  intro e he inner
  rw [mem_links,h.fold.branch,h.fresh]
  rcases mem_used.mp he with ht|ht
  · obtain ⟨a,b⟩ := h.fold.out_iff f.toDesign (f.sub ht)
    have eq : (upper h.fold.grow G.toEnds).a e = (upper h.fold.grow G.toEnds).b e :=
      not_not.mp inner
    obtain ⟨i,hi,w⟩ := h.label.edges.mem.mp (h.collapse ht (f.ext e ht)
      (a.symm.trans (eq.trans b)))
    exact ⟨i,mem_union_right _ hi,w⟩
  · obtain ⟨i,hi,w⟩ := mem_links.mp ht
    refine ⟨i,mem_union_left _ hi,?_⟩
    rw [mem_support,(h.contract old).old _ (F.branch_sub hi)]
    exact mem_support.mp w

end Layout
end
end GM

namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def freeNames : Code ℝ (fun x : ℕ × ℕ × Listing × List Ports =>
    GM.freeNames x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let s := (arg.fst.pair (arg.snd.snd.fst.seq numbered)).seq bag
  (((arg.fst.pair (arg.snd.fst.pair s)).seq slots).pair arg.snd.snd.snd).seq Code.zip

theorem freeNames_time (n k : ℕ) (l : Listing) (q : List Ports) :
    freeNames.time (n,k,l,q) ≤ (231*n+300)*l.length + (151*n+280)*k+140 := by
  let s := GM.bag n (GM.numbered l)
  have := slots_time n k s
  have := numbered_time l
  have p := bag_time n (GM.numbered l)
  have z := zip_time (W:=ℝ) (GM.slots n k s) q
  have le : (GM.slots n k s).length ≤ k := by
    unfold GM.slots; exact (List.length_filter_le ..).trans_eq List.length_range
  rw [GM.numbered,List.length_map] at p
  unfold freeNames
  scalar_time
  simp only [Nat.add_mul,s,GM.numbered] at *
  omega

end
end GM.P

