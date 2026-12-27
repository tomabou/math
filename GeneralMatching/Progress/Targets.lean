import GeneralMatching.Progress.Block

/-! 補題 6 の指定部分。全てが相異なる枝に属し、各部分に P から十分な量が入る。 -/
namespace GM
open Finset Move
noncomputable section

open scoped Classical in
def targets (F : Tree) (G : Network) (L : ℕ) (b r : ℕ → Money) (x : ℕ → ℕ) :=
  F.I.filter fun i => (0 < r i ∧ Frozen F r i) ∨ (i ∈ downSet F G L b x ∧ steady F r i)

def under (F : Tree) (S : Nodes) (i : ℕ) := F.D i ∩ S

variable {F : Tree} {G : Network} {K : Cycles} {R J : Nodes} {L : ℕ} {x : ℕ → ℕ}
  {c y b r : ℕ → Money} {i j a d e u v : ℕ} {ν : Nodes → ℤ}

@[simp] theorem mem_targets : i ∈ targets F G L b r x ↔ i ∈ F.I ∧
    ((0 < r i ∧ Frozen F r i) ∨ (i ∈ downSet F G L b x ∧ steady F r i)) := by
  classical
  exact mem_filter

@[simp] theorem mem_under : j ∈ under F J i ↔ j ∈ F.D i ∧ j ∈ J := mem_inter

theorem under_sub (F : Tree) (J : Nodes) (i : ℕ) : under F J i ⊆ J := inter_subset_right

theorem target_frozen (hi : i ∈ targets F G L b r x) : Frozen F r i :=
  (mem_targets.mp hi).2.elim And.right (fun h => h.2.frozen)

theorem target_eq (hi : i ∈ targets F G L b r x) (hj : j ∈ targets F G L b r x)
    (hd : j ∈ F.D i) : j = i := by
  rcases (mem_targets.mp hj).2 with t|t
  · exact by_contra fun ne => t.1.ne' (target_frozen hi _ hd ne)
  · exact (Tree.root_ne (mem_downSet.mp t.1).1 (mem_targets.mp hi).1 hd).symm

theorem target_single (hi : i ∈ targets F G L b r x) : under F (targets F G L b r x) i = {i} :=
  eq_singleton_iff_unique_mem.mpr ⟨mem_under.mpr ⟨F.self _ (mem_targets.mp hi).1,hi⟩,
    fun _ hj => target_eq hi (mem_under.mp hj).2 (mem_under.mp hj).1⟩

theorem targets_dis (F : Tree) (G : Network) (L : ℕ) (b r : ℕ → Money) (x : ℕ → ℕ) :
    ((targets F G L b r x : Nodes) : Set ℕ).PairwiseDisjoint F.D := by
  intro i hi j hj ne
  exact Tree.disjoint (mem_targets.mp hi).1 (mem_targets.mp hj).1
    (fun t => ne (target_eq hj hi t)) (fun t => ne (target_eq hi hj t).symm)

namespace Change
variable (h : Change F G K R c y L w b r x)
include h

theorem target_top (hi : i ∈ targets F G L b r x) : F.top i ∈ downSet F G L b x := by
  obtain ⟨ha,hp|ht⟩ := mem_targets.mp hi
  · exact h.down_of_drop (Tree.index ha) (Tree.located ha) hp.1
  · rw [Tree.own (mem_downSet.mp ht.1).1]; exact ht.1

theorem target_load (hi : i ∈ targets F G L b r x) : 2*L ≤ fromP F G b x i := by
  obtain ⟨ha,hp|ht⟩ := mem_targets.mp hi
  · rw [h.from_positive ha hp.1]; exact h.drop _ ha hp.1
  · exact (mem_downSet.mp ht.1).2.2

theorem all_targets : Parts (targets F G L b r x) (downSet F G L b x)
    (under F (targets F G L b r x)) := by
  refine Parts.members (fun _ _ => inter_subset_right) (fun i hi => ?_) ?_
  · exact ⟨_,h.target_top hi,mem_under.mpr ⟨Tree.located (mem_targets.mp hi).1,hi⟩⟩
  · intro i hi j hj v hv hw
    exact F.forest.uniq (mem_downSet.mp hi).1 (mem_downSet.mp hj).1
      (mem_under.mp hv).1 (mem_under.mp hw).1

theorem unselected (hi : i ∈ F.I) (emp : under F (targets F G L b r x) i = ∅) :
    steady F r i := by
  apply F.down_induction (P:=fun i => under F (targets F G L b r x) i = ∅ → steady F r i) _ i hi emp
  intro a ha ih eq
  have quiet (k) (hk : k ∈ F.C a) : steady F r k := by
    apply ih _ hk
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hj,t⟩ := mem_under.mp hj
    exact notMem_empty j (eq ▸ mem_under.mpr ⟨(mem_erase.mp (Tree.child_sub ha hk hj)).2,t⟩)
  have freeze : Frozen F r a := by
    intro v hv ne
    obtain ⟨k,hk,hv⟩ := Tree.under ha hv ne
    exact quiet _ hk _ hv
  intro v hv
  by_cases ne : v = a
  · subst v
    have hn : a ∉ targets F G L b r x := fun e =>
      notMem_empty a (eq ▸ mem_under.mpr ⟨F.self _ ha,e⟩)
    exact ((h.dec a ha).eq_or_lt.resolve_right (fun t =>
      hn (mem_targets.mpr ⟨ha,.inl ⟨t,freeze⟩⟩))).symm
  · exact freeze _ hv ne

theorem cover_down (hi : i ∈ downSet F G L b x) : (under F (targets F G L b r x) i).Nonempty := by
  have ha := F.roots (mem_downSet.mp hi).1
  apply nonempty_iff_ne_empty.mpr
  intro no
  have s := h.unselected ha no
  exact notMem_empty i (no ▸ mem_under.mpr
    ⟨F.self _ ha,mem_targets.mpr ⟨ha,.inr ⟨hi,s⟩⟩⟩)

theorem target_opens (hi : i ∈ F.I) (hj : j ∈ targets F G L b r x)
    (hd : j ∈ F.D i) (ne : j ≠ i) : i ∉ newcomers F y b r := by
  intro hu
  rcases (mem_targets.mp hj).2 with hp|ht
  · exact hp.1.ne' (h.below hu _ hd ne)
  · exact ne (Tree.root_ne (mem_downSet.mp ht.1).1 hi hd).symm

theorem target_port (hi : i ∈ targets F G L b r x) (hu : u ∈ F.D i) (hleaf : u ∈ G.V) :
    newTop F (newcomers F y b r) u ∈ exposed F y b r i := by
  rw [←h.leaves] at hleaf
  have lt := h.keep.tips hleaf
  have id := (mem_targets.mp hi).1
  have a := Tree.index (F:=h.keep.prune) lt
  have k := h.keep.prune.roots a
  have b' := h.keep.small k
  refine Tree.mem_exposed.mpr ⟨?_,a⟩
  rcases Tree.chain id b' hu (Tree.located (F:=h.keep.prune) lt) with t|t
  · have eq := by_contra fun ne => h.target_opens b' hi t ne k
    change h.keep.prune.top u ∈ F.D i
    rw [←eq]; exact F.self _ id
  · exact t

end Change
end
end GM
