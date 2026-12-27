import GeneralMatching.Owner.BuildCode

/-! 新しい根の情報だけを子の一巡で追加する。 -/
namespace GM.Owner
open Finset Search
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {z a b i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes}
open WM
variable {q : Tags} {l : Ports} {p' : Atlas} {y : ℕ → ℝ} {r' : ℕ → ℕ}

def extend (n : ℕ) (q : Tags) (z : ℕ) (l : Ports) := Trie.put n q (z,count n q (z,l))

structure Expanded (F H : Tree) (r r' : ℕ → ℕ) : Prop where
  heavy : Heavy H r'
  fixed : ∀ i ∈ F.I, r' i = r i

theorem heavy_grow (c : Crown F G y S z l) (h : Heavy F r)
    (fixed : ∀ i ∈ F.I, r' i = r i) (ha : a ∈ S) (eq : r' z = r a)
    (big : ∀ x ∈ S, (F.D x).card ≤ (F.D a).card) : Heavy c.fold.grow r' := by
  have kids : c.fold.grow.C z = S := c.children
  have old {i} (hi : i ∈ F.I) : c.fold.grow.D i = F.D i := c.fold.downeq hi
  have zs : z ∈ c.fold.grow.I := c.nodes.symm ▸ mem_insert_self ..
  have na := F.roots (c.sub ha)
  have members {i} (hi : i ∈ c.fold.grow.I) : i = z ∨ i ∈ F.I := by
    rw [c.nodes,mem_insert] at hi; exact hi
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rcases members hi with hit|hi
    · subst i; rw [eq]
      have t : z ∈ c.fold.grow.branch := c.fold.branch.symm ▸ mem_union_right _ (c.extra.symm ▸ mem_singleton_self _)
      exact (Tree.child_tips t).sub (kids.symm ▸ ha) (by rw [c.fold.tips na]; exact h.tip _ na)
    · rw [c.fold.tips hi,fixed _ hi]; exact h.tip _ hi
  · intro i hi
    rw [c.fold.branch,c.extra,mem_union,mem_singleton] at hi
    rcases hi with hi|rfl
    · obtain ⟨j,hj,m⟩ := h.trunk _ hi
      have v := F.branch_sub hi
      exact ⟨j,by rw [show c.fold.grow.C i = _ from c.fold.child_eq v]; exact hj,
        by rw [fixed _ v,fixed _ (F.kids _ v hj),m]⟩
    exact ⟨a,kids.symm ▸ ha,by rw [eq,fixed _ na]⟩
  · intro i hi j hj ne
    rcases members hi with rfl|hi
    · have ht := hj
      rw [kids] at ht
      have nj := F.roots (c.sub ht)
      have ja : j ≠ a := fun e => ne (by rw [e,eq,fixed _ na])
      have u := two_children zs hj (kids.symm ▸ ha) ja
      have v := big _ ht
      rw [old nj,old na] at u
      rw [old nj]; omega
    rw [show c.fold.grow.C i = _ from c.fold.child_eq hi] at hj
    have nj := F.kids _ hi hj
    rw [fixed _ nj,fixed _ hi] at ne
    rw [old nj,old hi]
    exact h.twice _ hi _ hj ne

theorem extend_ok (c : Crown F G y S z l) (h : Heavy F r) (t : Tagged n F r q)
    (sm : Peel.Short n F.I) (room : z < 2^n) :
    ∃ r', Expanded F c.fold.grow r r' ∧ Tagged n c.fold.grow r' (extend n q z l) := by
  have cat : Catalog S id (verts l) := c.ring.covers ▸ Catalog.ids c.ring.once
  have kids := c.sub.trans F.roots
  have eq := count_eq (i:=z) cat (RealizesAt.sub t kids)
  have zs : z ∈ c.fold.grow.branch := c.fold.branch.symm ▸ mem_union_right _ (c.extra.symm ▸ mem_singleton_self _)
  have order : Catalog (c.fold.grow.C z) id (verts l) := c.children.symm ▸ cat
  have sizes (j) (hj : j ∈ c.fold.grow.C z) : (tag F r j).1 = (c.fold.grow.D j).card := by
    rw [show c.fold.grow.D j = _ from c.fold.downeq (kids (c.children ▸ hj))]; rfl
  obtain ⟨a,ha,v,big⟩ := score_winner zs order sizes
  rw [c.children] at ha
  have maximum (x) (hx : x ∈ S) : (F.D x).card ≤ (F.D a).card := by
    have le := big x (c.children.symm ▸ hx)
    rwa [show c.fold.grow.D x = _ from c.fold.downeq (kids hx),
      show c.fold.grow.D a = _ from c.fold.downeq (kids ha)] at le
  let r' := fun i => if i = z then (count n q (z,l)).2 else r i
  have fixed (i) (hi : i ∈ F.I) : r' i = r i := if_neg (fun e : i = z => c.fresh (e ▸ hi))
  refine ⟨r',⟨heavy_grow c h fixed ha (by simp only [r',if_pos rfl,eq]; exact v) maximum,fixed⟩,?_⟩
  intro i hi
  rw [c.nodes,mem_insert] at hi
  unfold extend Trie.put; dsimp only
  rcases hi with hit|hi
  · subst i; rw [Trie.get_set_self]
    apply congrArg some
    refine Prod.ext ?_ (by simp [tag,r'])
    change (count n q (z,l)).1 = (c.fold.grow.D z).card
    rw [eq]
    exact score_size (c.fold.grow.branch_sub zs) order sizes
  · rw [Trie.get_set_ne _ _ _ room (sm _ hi) (fun e => c.fresh (e ▸ hi)),t _ hi]
    simp only [tag,fixed _ hi,show c.fold.grow.D i = _ from c.fold.downeq hi]

end
end GM.Owner

