import GeneralMatching.Owner.Count

/-! 親から子へ代表の飛び先を記録する。 -/
namespace GM.Owner
open Finset Search
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {z a b i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes}

open WM

def markAt (n : ℕ) (q : Tags) (d : Indices) (t : Atlas) (a : Named) : Mark :=
  (Trie.get n d a.1).elim (a.1,none) fun j =>
    let r := (sizeAt n q j).2
    if decide ((sizeAt n q a.1).2 = r) then pin n t j else (a.1,some r)

def install (n : ℕ) (l : Listing) (q : Tags) :=
  pass n l (markAt n q (parents n l))

def recipe (F : Tree) (r : ℕ → ℕ) (h : ℕ → Mark) (i : ℕ) : Mark :=
  if i ∈ F.R then (i,none)
  else if r i = r (F.parent i) then h (F.parent i) else (i,some (r (F.parent i)))

theorem exists_recipe (F : Tree) (r : ℕ → ℕ) :
    ∃ h, ∀ i ∈ F.I, recipe F r h i = h i := by
  suffices ∀ n, ∃ h, ∀ i ∈ F.I, F.depth i < n → recipe F r h i = h i by
    obtain ⟨h,a⟩ := this (F.I.card+1)
    exact ⟨h,fun _ hi => a _ hi (Nat.lt_succ_of_le (card_le_card (filter_subset ..)))⟩
  intro n
  induction n with
  | zero => exact ⟨fun _ => (0,none),by intros; omega⟩
  | succ n ih =>
    obtain ⟨h,a⟩ := ih
    refine ⟨recipe F r h,?_⟩
    intro i hi lt
    by_cases root : i ∈ F.R
    · simp [recipe,root]
    obtain ⟨ha,hb⟩ := Tree.up hi root
    rw [Tree.depth_child ha hb] at lt
    unfold recipe
    rw [if_neg root,if_neg root]
    split
    · exact a _ ha (by omega)
    · rfl

variable {q : Tags} {l : Listing} {f : ℕ → Mark}

theorem inherited (h : Heavy F r) (hf : ∀ i ∈ F.I, recipe F r f i = f i) :
    ∀ i ∈ F.I, f (r i) = f i := by
  refine F.down_induction (P:=fun i => f (r i) = f i) ?_
  intro i hi ih
  by_cases leaf : i ∈ F.leaves
  · rw [h.itself leaf]
  obtain ⟨j,hj,e⟩ := h.trunk _ (Tree.mem_branch.mpr ⟨hi,leaf⟩)
  rw [e,ih _ hj,←hf _ (F.kids _ hi hj),recipe,if_neg (Tree.nonroot hi hj),
    Tree.parent_eq hi hj,if_pos e.symm]

theorem install_ok (d : Design F G K) (o : Ordered F K l) (sm : Peel.Short n F.I)
    (h : Heavy F r) (t : Tagged n F r q) : Stamped n F r (install n l q) := by
  obtain ⟨f,hf⟩ := exists_recipe F r
  have up := parents_ok o d sm
  have a : RealizesAt n (install n l q) F.I f := by
    refine o.preorder sm ?_
    intro i hi b hb
    rw [←hf i hi]
    unfold recipe markAt
    simp only [named]
    by_cases root : i ∈ F.R
    · rw [if_pos root,up.missing _ (sm _ hi) (fun hm => (mem_sdiff.mp hm).2 root)]
      rfl
    obtain ⟨p1,p2⟩ := Tree.up hi root
    rw [if_neg root,up.present _ (mem_sdiff.mpr ⟨hi,root⟩)]
    change (if decide ((sizeAt n q i).2 = (sizeAt n q (F.parent i)).2) then
      pin n b (F.parent i) else (i,some (sizeAt n q (F.parent i)).2)) = _
    have eq1 := RealizesAt.lookup t hi (0,0)
    have eq2 := RealizesAt.lookup t p1 (0,0)
    simp only [sizeAt,eq1,eq2,tag]
    simp only [pin,Trie.lookup,hb _ p1 p2,Option.getD_some,decide_eq_true_eq]
  have eq {i} (hi : i ∈ F.I) :
      pin n (install n l q) (r i) = f i :=
    (a.lookup (F.leaves_sub (h.leaf hi)) _).trans (inherited h hf i hi)
  refine ⟨h,?_,?_⟩
  · intro i hi
    rw [eq (F.roots hi),←hf _ (F.roots hi),recipe,if_pos hi]
  · intro i hi j hj ne
    have hm := F.kids _ hi hj
    rw [eq hm,←hf j hm,recipe,if_neg (Tree.nonroot hi hj),Tree.parent_eq hi hj,if_neg ne]

end
end GM.Owner

