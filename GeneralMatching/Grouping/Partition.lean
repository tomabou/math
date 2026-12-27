import GeneralMatching.Grouping.Market

/-! 縮約された森での辺、未被覆数、次の探索に渡す実際のマッチング。 -/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}

def RootPairs (F : Tree) (G : Network) (E : Nodes) (M : List ℕ) (d : ℕ) :=
  ∃ S ⊆ F.R, Pairs (upper F G.toEnds) M S ∧ OnEdges E M ∧
    F.R.card = d+S.card

theorem Pairs.congr {k : Ends} {M : List ℕ} (p : Pairs g M S)
    (eq : ∀ e ∈ M, k.a e = g.a e ∧ k.b e = g.b e) : Pairs k M S := by
  have ev : k.vertices M = g.vertices M := by
    unfold Ends.vertices
    rw [List.map_congr_left (fun i hi => (eq i hi).1),List.map_congr_left (fun i hi => (eq i hi).2)]
  exact ⟨ev.symm ▸ p.once,ev ▸ p.covers⟩

theorem Tree.Fold.out_iff (P : F.Fold) (h : Design F G K) (he : e ∈ G.E) :
    (upper P.grow G.toEnds).a e = P.group ((upper F G.toEnds).a e) ∧
    (upper P.grow G.toEnds).b e = P.group ((upper F G.toEnds).b e) :=
  ⟨P.at_node (h.ends he).1,P.at_node (h.ends he).2⟩

theorem Tree.Fold.adj (P : F.Fold) (h : Frame F G K T) :
    (upper P.grow G.toEnds).adj (used F K T) i j ↔
      ((upper F G.toEnds).rename P.group).adj T i j ∨
      (i = j ∧ (upper P.grow G.toEnds).adj (links F K) i j) := by
  have eq (e) (he : e ∈ G.E) : (upper P.grow G.toEnds).joins i e j ↔
      ((upper F G.toEnds).rename P.group).joins i e j := by
    obtain ⟨a,b⟩ := P.out_iff h.toDesign he
    rw [Ends.joins,a,b]; rfl
  constructor
  · rintro ⟨e,he,t⟩
    rcases mem_used.mp he with he|he
    · exact Or.inl ⟨_,he,(eq _ (h.sub he)).mp t⟩
    · have inner := h.internal he
      have a := (eq _ (h.valid he)).mp t
      have ie : i = j := by
        by_contra ne
        have ho := a.ne ne
        exact inner (fun k => ho (congrArg P.group k))
      exact Or.inr ⟨ie,_,he,t⟩
  · rintro (⟨e,he,t⟩|⟨_,e,he,t⟩)
    · exact ⟨_,mem_used.mpr (.inl he),(eq _ (h.sub he)).mpr t⟩
    · exact ⟨_,mem_used.mpr (.inr he),t⟩

namespace Layout
variable (h : Layout F (upper F G.toEnds) T N L n z A B H)
include h

theorem contract (old : ∀ i ∉ N, L i = K i) : Contract G K T h.fold L := by
  refine ⟨fun i hi => old _ (disjoint_left.mp h.new.symm hi),?_,?_⟩
  · intro i hi; rw [h.fresh] at hi
    rw [h.block_new hi]; exact h.label.cycle _ hi
  · intro i hi; rw [h.fresh] at hi
    exact (h.label.edges.sub hi).trans h.split.sub

theorem partition (f : Frame F G K T) :
    Partition h.fold.grow G (used F K T) N h.market := by
  refine ⟨h.left,sdiff_subset,disjoint_sdiff,h.market_fresh,?_,?_,?_,?_,?_⟩
  · rw [h.fold.branch,h.fresh]; exact subset_union_right
  · intro i hi
    rw [h.member_eq hi,h.fresh_eq (mem_sdiff.mp hi).1]
  · intro i hi j a ne
    rw [h.fold.adj f] at a
    exact h.touch hi (a.resolve_right (fun t => ne t.1)) ne
  · intro i hi j _ a
    rw [h.fold.adj f]
    exact .inl (h.access hi a)
  · have eq : h.fold.grow.R \ (h.market.A ∪ h.market.D) = ∅ := by
      change h.fold.B \ (A ∪ (h.fold.B \ A)) = ∅
      rw [union_sdiff_of_subset h.left,sdiff_self]; rfl
    exact ⟨[],eq.symm ▸ Pairs.nil _,by simp [OnEdges]⟩

theorem initial_pairs (f : Frame F G K T) :
    RootPairs h.fold.grow G (used F K T) z.1.2 h.market.deficit := by
  have p := h.split.chosen
  refine ⟨A∪B,union_subset h.left h.mate,?_,fun _ he => mem_used.mpr (.inl (p.used _ he)),?_⟩
  · exact p.pairs.congr (fun e he => by
      obtain ⟨a,b⟩ := h.fold.out_iff f.toDesign (f.sub (p.used e he))
      exact ⟨a.trans (h.fixed (p.pairs.left he)).2,b.trans (h.fixed (p.pairs.right he)).2⟩)
  · have eq : h.market.deficit + A.card = (h.fold.B \ A).card := h.market.deficit_eq
    have sum := card_sdiff_add_card_eq_card h.left
    rw [card_union_of_disjoint p.apart,p.balance]
    change h.fold.B.card = _
    omega

end Layout
end
end GM
