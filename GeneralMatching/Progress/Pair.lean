import GeneralMatching.Progress.Region

/-! 割当ての使用辺を任意に選ぶ証明。割当ての取り方を変えても空く数は同じ。 -/
namespace GM
open Finset Marks
noncomputable section

def Paired (g : Ends) (E S : Nodes) := ∃ M, Pairs g M S ∧ OnEdges E M

variable {F : Tree} {G : Network} {R N A B E S T : Nodes} {m : Market}
  {g : Ends} {f : ℕ → ℕ} {l k : List ℕ} {i j e : ℕ}

theorem Pairs.split (p : Pairs g (l++k) S) :
    ∃ U V, S = U ∪ V ∧ Disjoint U V ∧ Pairs g l U ∧ Pairs g k V := by
  have pl := p.of_sublist (List.sublist_append_left ..)
  have pk := p.of_sublist (List.sublist_append_right ..)
  have eq : S = (g.vertices l).toFinset ∪ (g.vertices k).toFinset := by
    ext i
    simp only [p.mem,mem_union,List.mem_toFinset,Ends.mem_vertices,List.mem_append]
    aesop
  refine ⟨_,_,eq,?_,pl,pk⟩
  apply card_union_eq_card_add_card.mp
  rw [←eq,pl.card,pk.card,p.card,List.length_append,Nat.mul_add]

theorem Paired.join (p : Paired g E S) (q : Paired g E T) (dis : Disjoint S T) :
    Paired g E (S∪T) := by
  obtain ⟨M,a,u⟩ := p
  obtain ⟨L,b,v⟩ := q
  exact ⟨_,a.append b dis,fun _ he => (List.mem_append.mp he).elim (u _) (v _)⟩

theorem Paired.one (h : g.adj E i j) (ne : i ≠ j) : Paired g E {i,j} := by
  obtain ⟨e,he,a⟩ := h
  exact ⟨[e],Pairs.single a ne,fun _ hd => (List.mem_singleton.mp hd).symm ▸ he⟩

theorem Paired.of_assign {r : Link} (a : Assign A B r f)
    (edge : ∀ i ∈ A, g.adj E i (f i)) (sep : Disjoint A B) :
    Paired g E (A ∪ A.image f) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨[],by simp; exact Pairs.nil _,by simp [OnEdges]⟩
  | @insert i A hi ih =>
    have sub := subset_insert i A
    have p := ih (a.part sub) (fun _ he => edge _ (sub he)) (Disjoint.mono_left sub sep)
    have hm := mem_insert_self i A
    have hf := a.maps _ hm
    have single := one (edge _ hm) (fun eq => disjoint_left.mp sep hm (eq.symm ▸ hf))
    have d : Disjoint ({i,f i} : Nodes) (A ∪ A.image f) := by
      refine disjoint_left.mpr ?_
      intro v hv hu
      rcases mem_insert.mp hv with rfl|hv
      · exact (mem_union.mp hu).elim hi (fun x =>
          disjoint_left.mp sep hm ((a.part sub).image_sub x))
      · obtain rfl := mem_singleton.mp hv
        rcases mem_union.mp hu with ha|ha
        · exact disjoint_left.mp sep (sub ha) hf
        obtain ⟨j,hj,hj'⟩ := mem_image.mp ha
        exact hi (a.inj (sub hj) hm hj' ▸ hj)
    rw [image_insert]
    convert single.join p d using 1
    ext v; simp only [mem_union,mem_insert,mem_singleton]; tauto

theorem Partition.pair (p : Partition F G R N m) (a : Assign m.A m.D m.R f) :
    Paired (upper F G.toEnds) R (F.R \ vacant m.A m.D f) := by
  have left := Paired.of_assign a (g:=upper F G.toEnds)
    (fun i hi => p.reach _ hi _ (a.maps _ hi) (a.edge _ hi)) p.apart
  have sub : m.A ∪ m.A.image f ⊆ m.A ∪ m.D := union_subset_union Subset.rfl a.image_sub
  have z := left.join (show Paired _ _ _ from p.rest) (Disjoint.mono_left sub disjoint_sdiff)
  have eq : m.A ∪ m.A.image f ∪ (F.R \ (m.A ∪ m.D)) = F.R \ vacant m.A m.D f := by
    ext v
    simp only [mem_union,mem_sdiff,mem_vacant]
    have ha : v ∈ m.A → v ∈ F.R := fun h => p.left h
    have hd : v ∈ m.D → v ∈ F.R := fun h => p.right h
    have hi : v ∈ m.A.image f → v ∈ m.D := fun h => a.image_sub h
    have hn : v ∈ m.A → v ∉ m.D := fun h => disjoint_left.mp p.apart h
    tauto
  exact eq ▸ z

end
end GM
