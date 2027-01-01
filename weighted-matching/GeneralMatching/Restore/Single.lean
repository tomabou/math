import GeneralMatching.Restore.Proof

/-! 外辺の端点が属する子を一つ残し、残りを閉路順に対にする。 -/
namespace GM.Restore
open Finset Search Owner WM
noncomputable section
variable {F : Tree} {G : Network} {K : Cycles} {z a b i j k v w e n m : ℕ}
  {r : ℕ → ℕ} {S T : Nodes} {M N X : List ℕ} {q : Tags} {t : Atlas}
  {l : Listing} {y : ℕ → ℝ}

def Holds (F : Tree) (G : Network) (M : List ℕ) (i v : ℕ) :=
  v ∈ F.D i ∧ v ∈ G.V ∧ ∃ e ∈ M, G.atVertex e v

theorem Holds.extend (h : Holds F G M i v) (sub : M ⊆ N) : Holds F G N i v := by
  obtain ⟨a,b,e,c,d⟩ := h
  exact ⟨a,b,e,sub c,d⟩

theorem point {g : Ends} {f : ℕ → ℕ} (h : g.atVertex e v) :
    (g.rename f).atVertex e (f v) := h.imp (congrArg f) (congrArg f)

theorem Holds.covers (h : Holds F G M i v) (hr : i ∈ F.R) :
    ∃ e ∈ M, (upper F G.toEnds).atVertex e i := by
  obtain ⟨hv,_,e,he,u⟩ := h
  exact ⟨e,he,(Tree.top_eq hr hv) ▸ point (f:=F.top) u⟩

theorem Ready.any (h : Ready F G K M) (hi : i ∈ F.R) :
    ∃ v, Holds F G M i v := by
  obtain ⟨e,he,r⟩ := h.pairs.mem.mp hi
  obtain ⟨ha,hb⟩ := h.ends (h.edges _ he)
  obtain ⟨ma,mb⟩ := G.bounds _ (h.edges _ he)
  rcases r with r|r
  · exact ⟨G.a e,(show F.top (G.a e) = i from r) ▸ Tree.located ha,ma,e,he,.inl rfl⟩
  · exact ⟨G.b e,(show F.top (G.b e) = i from r) ▸ Tree.located hb,mb,e,he,.inr rfl⟩

theorem Holds.release (h : Holds F G M z v) (o : Unfold F 0 z) (d : Design F G K) :
    o.tree.top v ∈ F.C z ∧ Holds o.tree G M (o.tree.top v) v := by
  have hv := o.keep.tips (d.leaves.symm ▸ h.2.1)
  exact ⟨o.new_top hv (Tree.top_eq o.root h.1),Tree.located hv,h.2⟩

structure Added (F : Tree) (G : Network) (K : Cycles) (z a : ℕ) (X : List ℕ) : Prop where
  cycle : OnEdges (links F K) X
  matchC : ∀ o : Unfold F 0 z, Pairs (upper o.tree G.toEnds) X ((F.C z).erase a)

theorem around_ok (d : Design F G K) (hz : z ∈ F.branch) (ha : a ∈ F.C z) :
    Added F G K z a (GM.around a (K z)) := by
  have r := (d.lower hz).pairs ha
  refine ⟨fun e he => mem_links.mpr ⟨z,hz,mem_support.mpr (r.2 he)⟩,?_⟩
  intro o
  have t : Ring (upper o.tree G.toEnds).joins (F.C z) (K z) :=
    (d.cycle _ hz).change fun _ hi _ _ _ hj w =>
      Tree.upper_joins (o.inside hi) (o.inside hj) w
  exact (t.pairs ha).1

theorem Ready.add (h : Ready F G K M) (o : Unfold F 0 z) (ha : a ∈ F.C z)
    (v : Holds o.tree G M a w) (x : Added F G K z a X) :
    Ready o.tree G K (X++M) := by
  have d := h.restrict o.keep
  have c := x.matchC o
  refine ⟨d,fun e he => (List.mem_append.mp he).elim (fun t => h.valid (x.cycle _ t)) (h.edges e),
    Pairs.of_cover ?_ ?_⟩
  · intro i hi
    have orig := hi
    rw [o.roots] at hi
    rcases mem_union.mp hi with g|g
    · obtain ⟨_,e⟩ := mem_erase.mp g
      obtain ⟨v,hv⟩ := h.any e
      exact (Holds.extend (F:=o.tree) (G:=G) (M:=M) (N:=X++M) (i:=i) (v:=v) hv
        (fun _ t => List.mem_append_right _ t)).covers orig
    · by_cases eq : i = a
      · subst i; exact (v.extend (N:=X++M) (fun _ t => List.mem_append_right _ t)).covers
          orig
      obtain ⟨e,he,t⟩ := c.mem.mp (mem_erase.mpr ⟨eq,g⟩)
      exact ⟨e,List.mem_append_left _ he,t⟩
  · have a1 := h.pairs.card
    have a2 := c.card
    rw [card_erase_of_mem ha] at a2
    have le := card_pos.mpr (show F.R.Nonempty from ⟨z,o.root⟩)
    have le' := card_pos.mpr (show (F.C z).Nonempty from ⟨a,ha⟩)
    rw [o.roots,card_union_of_disjoint (o.dis.mono_left (erase_subset ..)),card_erase_of_mem o.root,
      List.length_append]
    omega

end
end GM.Restore

