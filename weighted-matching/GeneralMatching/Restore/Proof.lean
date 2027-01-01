import GeneralMatching.Owner.EditCode

/-! 根での完全マッチングを全体に持ち上げるための証明条件。 -/
namespace GM.Restore
open Finset Search Owner WM
noncomputable section
variable {F : Tree} {G : Network} {K : Cycles} {z a b i j k v w e n m : ℕ}
  {r : ℕ → ℕ} {S T : Nodes} {M N X : List ℕ} {q : Tags} {t : Atlas}
  {l : Listing} {y : ℕ → ℝ}


structure Ready (F : Tree) (G : Network) (K : Cycles) (M : List ℕ) : Prop
    extends Design F G K where
  edges : OnEdges G.E M
  pairs : Pairs (upper F G.toEnds) M F.R

structure Filled (F : Tree) (G : Network) (K : Cycles) (M N : List ℕ) : Prop where
  spans : Spans G N
  cuts : UnitCuts F G.toEnds N
  more : M ⊆ N
  uses : ∀ e ∈ N, e ∈ M ∨ e ∈ links F K

structure Order (F : Tree) (K : Cycles) (l : Listing) : Prop where
  rows : Catalog F.branch (named K) l
  prev : l.Pairwise fun a b => a.1 ∉ F.C b.1

theorem order (h : Ordered F K l) (d : Design F G K) : Order F K (l.filter GM.fork) :=
  ⟨h.list.mask F.branch_sub (fun _ hi => fork_iff d hi),h.before.filter _⟩

theorem Order.step {u : Named} (h : Order F K (u::l)) :
    ∃ z, u = named K z ∧ ∃ o : Unfold F 0 z, Order o.tree K l := by
  obtain ⟨z,hz,rfl⟩ := h.rows.mem.mp List.mem_cons_self
  have root : z ∈ F.R := by
    by_contra no
    obtain ⟨hi,hj⟩ := Tree.up (F.branch_sub hz) no
    have b : F.parent z ∈ F.branch := Tree.mem_branch.mpr ⟨hi,by
      intro t; rw [(Tree.mem_leaf.mp t).2] at hj; exact notMem_empty _ hj⟩
    have ne : named K (F.parent z) ≠ named K z :=
      fun eq => Tree.child_ne hi hj (congrArg Prod.fst eq.symm)
    have e := (List.mem_cons.mp (h.rows.get b)).resolve_left ne
    exact (List.pairwise_cons.mp h.prev).1 _ e hj
  let o : Unfold F 0 z := ⟨root,hz,rfl⟩
  refine ⟨z,rfl,o,⟨?_,(List.pairwise_cons.mp h.prev).2⟩⟩
  obtain ⟨v,nd,eq,he⟩ := h.rows.order
  cases v with
  | nil => contradiction
  | cons i v =>
    rw [List.map_cons,List.cons.injEq] at he
    have e : z = i := congrArg Prod.fst he.1
    have hn := List.nodup_cons.mp nd
    refine ⟨v,hn.2,?_,he.2⟩
    rw [Unfold.tree,Tree.Keep.prune_branch]
    have sub : v.toFinset ⊆ F.I := by
      rw [List.toFinset_cons] at eq
      exact (subset_insert i _).trans (eq.symm ▸ F.branch_sub)
    rw [←eq,List.toFinset_cons,←e]
    rw [←e] at hn
    ext x
    simp only [mem_inter,mem_erase,mem_insert]
    have nx : x ∈ v.toFinset → x ≠ z := fun t k => hn.1 (k ▸ List.mem_toFinset.mp t)
    exact ⟨fun t => ⟨⟨nx t,sub t⟩,.inr t⟩,fun t => t.2.resolve_left t.1.1⟩

theorem Ready.base (h : Ready F G K M) (e : F.branch = ∅) : Filled F G K M M := by
  have eq : F.leaves = F.I := Subset.antisymm F.leaves_sub (sdiff_eq_empty_iff_subset.mp e)
  have roots : F.R = G.V := by
    rw [←h.leaves,eq]
    refine Subset.antisymm F.roots ?_
    intro i hi
    by_contra nr
    obtain ⟨a,b⟩ := Tree.up hi nr
    rw [(Tree.mem_leaf.mp (eq.symm ▸ a)).2] at b
    exact notMem_empty _ b
  have same : (upper F G.toEnds).vertices M = G.vertices M := by
    apply congrArg₂ List.append <;> apply List.map_congr_left <;> intro i hi
    · exact Tree.own (roots.symm ▸ (G.bounds _ (h.edges _ hi)).1)
    · exact Tree.own (roots.symm ▸ (G.bounds _ (h.edges _ hi)).2)
  have pairs : Spans G M := ⟨⟨same ▸ h.pairs.once,by rw [←same,h.pairs.covers,roots]⟩,h.edges⟩
  exact ⟨pairs,fun _ hi => Tree.cross_leaf h.leaves pairs (eq.symm ▸ hi),
    List.Subset.refl _,fun _ hi => .inl hi⟩

theorem Ready.cross (h : Ready F G K M) (hi : z ∈ F.R)
    (more : M ⊆ N) (sub : ∀ e ∈ N, e ∈ M ∨ e ∈ links F K) :
    (cut G.toEnds (F.D z) N).card = 1 := by
  have eq : cut G.toEnds (F.D z) N = cut (upper F G.toEnds) {z} M := by
    ext e
    rw [mem_cut,mem_cut]
    constructor
    · rintro ⟨he,w⟩
      have v : e ∈ G.E := (sub _ he).elim (h.edges e) (fun a => h.valid a)
      obtain ⟨ha,hb⟩ := h.ends v
      exact ⟨(sub _ he).resolve_right fun l => h.internal l (Tree.cross_out hi ha hb w),
        (Tree.root_cross hi ha hb).mp w⟩
    · rintro ⟨he,w⟩
      obtain ⟨ha,hb⟩ := h.ends (h.edges _ he)
      exact ⟨more he,(Tree.root_cross hi ha hb).mpr w⟩
  rw [eq]; exact h.pairs.cross_one hi

theorem Ready.restore (h : Ready F G K M) (o : Unfold F 0 z)
    (added : OnEdges (links F K) X) (t : Filled o.tree G K (X++M) N) : Filled F G K M N := by
  have more : M ⊆ N := fun _ he => t.more (List.mem_append_right X he)
  have sub : ∀ e ∈ N, e ∈ M ∨ e ∈ links F K := by
    intro e he
    rcases t.uses e he with w|w
    · exact (List.mem_append.mp w).elim (fun a => .inr (added _ a)) Or.inl
    obtain ⟨j,hj,v⟩ := mem_links.mp w
    rw [Unfold.tree,Tree.Keep.prune_branch] at hj
    exact .inr (mem_links.mpr ⟨_,(mem_inter.mp hj).2,v⟩)
  refine ⟨t.spans,?_,more,sub⟩
  intro i hi
  by_cases eq : i = z
  · subst i; exact h.cross o.root more sub
  exact t.cuts i (mem_erase.mpr ⟨eq,hi⟩)

theorem verified (h : Sound F G K y) (m : Search.Matching (board F G y) M 0) (f : Filled F G K M N) :
    Minimum G N := by
  obtain ⟨_,_,_,v,_⟩ := m
  have a : Realizes F G G.w y N := ⟨h.dual,f.spans,fun e he =>
    (f.uses e he).elim (fun b => (mem_board.mp (v _ b)).2) (h.links_ok _),f.cuts⟩
  exact ⟨f.spans,fun _ => a.cheapest⟩

theorem ready (h : Sound F G K y) (m : Search.Matching (board F G y) M 0) :
    Ready F G K M := by
  obtain ⟨S,sub,p,w,eq⟩ := m
  have a := eq_of_subset_of_card_le sub (by omega)
  rw [a] at p
  exact ⟨h.toDesign,fun _ he => board_sub _ _ _ (w _ he),p⟩

end
end GM.Restore

