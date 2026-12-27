import GeneralMatching.Owner.Access

/-! 子から親への走査で表の値を決める。計算の定義に不動点探索は含まれない。 -/
namespace GM.Owner
open Finset Search
noncomputable section

open WM
abbrev Tag := ℕ × ℕ
abbrev Tags := Trie.T Tag
abbrev Score := ℕ × Tag

def tag (F : Tree) (r : ℕ → ℕ) (i : ℕ) : Tag := ((F.D i).card,r i)
def peak (a : Tag) (b : Score) : Score :=
  (a.1+b.1,if decide (b.2.1 ≤ a.1) then a else b.2)
def score (i : ℕ) (l : List Tag) : Score := l.foldr peak (0,0,i)
def summarize (i : ℕ) (l : List Tag) : Tag := ((score i l).1+1,(score i l).2.2)
def sizeAt (n : ℕ) (q : Tags) (i : ℕ) : Tag := Trie.lookup n q i (0,0)
def count (n : ℕ) (q : Tags) (a : Named) :=
  summarize a.1 (a.2.map fun x => sizeAt n q x.1)
def tags (n : ℕ) (l : Listing) := pass n l.reverse (count n)
def Tagged (n : ℕ) (F : Tree) (r : ℕ → ℕ) (q : Tags) :=
  RealizesAt n q F.I (tag F r)

variable {F H : Tree} {G : Network} {K : Cycles} {z a b i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes}

variable {q : Tags} {l : Listing} {c : Ports} {A : Type}

theorem down_solve [Nonempty A] (F : Tree) (g : (ℕ → A) → ℕ → A)
    (dep : ∀ i ∈ F.I, ∀ f k, (∀ j ∈ F.C i, f j = k j) → g f i = g k i) :
    ∃ f, ∀ i ∈ F.I, g f i = f i := by
  suffices ∀ n, ∃ f, ∀ i ∈ F.I, (F.D i).card < n → g f i = f i by
    obtain ⟨f,h⟩ := this (F.I.card+1)
    exact ⟨f,fun i hi => h i hi (Nat.lt_succ_of_le (card_le_card (F.sub _ hi)))⟩
  intro n
  induction n with
  | zero => exact ⟨fun _ => Classical.arbitrary A,by intros; omega⟩
  | succ n ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨g f,fun i hi hle => dep i hi _ _ fun j hj => ?_⟩
    exact h j (F.kids _ hi hj) ((Tree.less hi hj).trans_le (Nat.le_of_lt_succ hle))

theorem score_sum (i : ℕ) (t : List Tag) :
    (score i t).1 = (t.map Prod.fst).sum := by
  induction t with
  | nil => rfl
  | cons a t ih => exact congrArg (a.1+·) ih

theorem score_max (i : ℕ) (t : List Tag) (a : Tag) (h : a ∈ t) :
    a.1 ≤ (score i t).2.1 := by
  induction t with
  | nil => contradiction
  | cons b t ih =>
    change _ ≤ (peak b (score i t)).2.1
    unfold peak; dsimp only; simp only [decide_eq_true_eq]
    rcases List.mem_cons.mp h with rfl|h
    · split <;> omega
    · have := ih h; split <;> omega

theorem score_mem (i : ℕ) (t : List Tag) :
    (score i t).2 = (0,i) ∨ (score i t).2 ∈ t := by
  induction t with
  | nil => exact .inl rfl
  | cons b t ih =>
    change (peak b (score i t)).2 = _ ∨ (peak b (score i t)).2 ∈ _
    unfold peak; dsimp only
    split
    · exact .inr List.mem_cons_self
    · exact ih.imp_right (List.mem_cons_of_mem _)

theorem count_eq {f : ℕ → Tag} (k : Catalog S id (verts c)) (v : RealizesAt n q S f) :
    count n q (i,c) = summarize i ((verts c).map f) := by
  unfold count; dsimp only
  rw [verts,List.map_map]
  exact congrArg (summarize i) (List.map_congr_left fun x hx =>
    v.lookup (show x.1 ∈ S by rw [←k.indices.2]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hx)) _)

theorem score_size (hi : i ∈ F.I) (k : Catalog (F.C i) id (verts c))
    {f : ℕ → Tag} (known : ∀ j ∈ F.C i, (f j).1 = (F.D j).card) :
    (summarize i ((verts c).map f)).1 = (F.D i).card := by
  rw [Tree.card_down hi,add_comm]
  unfold summarize; simp only [score_sum,List.map_map]
  exact congrArg (·+1) ((k.sum (Prod.fst ∘ f)).trans (sum_congr rfl known))

theorem score_winner (hi : i ∈ F.branch) (k : Catalog (F.C i) id (verts c))
    {f : ℕ → Tag} (known : ∀ j ∈ F.C i, (f j).1 = (F.D j).card) :
    ∃ j ∈ F.C i, (summarize i ((verts c).map f)).2 = (f j).2 ∧
      ∀ x ∈ F.C i, (F.D x).card ≤ (F.D j).card := by
  have top (j) (hj : j ∈ F.C i) : (F.D j).card ≤ (score i ((verts c).map f)).2.1 := by
    rw [←known _ hj]; exact score_max _ _ _ (List.mem_map_of_mem (k.get hj))
  rcases score_mem i ((verts c).map f) with eq|mem
  · obtain ⟨j,hj⟩ := Tree.branches hi
    have big := top _ hj
    rw [eq] at big
    exact (not_lt.mpr big (card_pos.mpr ⟨j,F.self _ (F.kids _ (F.branch_sub hi) hj)⟩)).elim
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
  have hm : j ∈ F.C i := k.indices.2 ▸ List.mem_toFinset.mpr hj
  have h2 := congrArg Prod.snd eq.symm
  refine ⟨j,hm,h2,?_⟩
  intro x hx
  rw [←known j hm,eq]; exact top _ hx


theorem two_children (hi : i ∈ F.I) (ha : a ∈ F.C i) (hb : b ∈ F.C i) (ne : a ≠ b) :
    (F.D a).card + (F.D b).card ≤ (F.D i).card := by
  have h := card_le_card (show F.D a ∪ F.D b ⊆ F.D i from
    union_subset ((Tree.child_sub hi ha).trans (erase_subset ..))
      ((Tree.child_sub hi hb).trans (erase_subset ..)))
  rw [card_union_of_disjoint ((F.split _ hi).dis ha hb ne)] at h; exact h

theorem compute_tags (d : Design F G K) (o : Ordered F K l) (sm : Peel.Short n F.I) :
    ∃ r, Heavy F r ∧ Tagged n F r (tags n l) := by
  let g := fun (f : ℕ → Tag) i => summarize i ((verts (K i)).map f)
  obtain ⟨f,hf⟩ := down_solve F g (by
    intro i hi f h eq
    refine congrArg (summarize i) (List.map_congr_left ?_)
    intro j hj
    exact eq j ((d.child_order hi).indices.2 ▸ List.mem_toFinset.mpr hj))
  have first (i) (hi : i ∈ F.I) : (f i).1 = (F.D i).card := by
    refine F.down_induction (P:=fun j => (f j).1 = (F.D j).card) ?_ _ hi
    intro j hj ih
    rw [← hf j hj]
    exact score_size hj (d.child_order hj) ih
  have choose {i} (hi : i ∈ F.branch) :
      ∃ j ∈ F.C i, (f i).2 = (f j).2 ∧ ∀ x ∈ F.C i, (F.D x).card ≤ (F.D j).card := by
    rw [←hf _ (F.branch_sub hi)]
    exact score_winner hi (d.child_order (F.branch_sub hi)) (fun j hj =>
      first j (F.kids _ (F.branch_sub hi) hj))
  let r := fun i => (f i).2
  refine ⟨r,⟨?_,?_,?_⟩,?_⟩
  · refine F.down_induction (P:=fun i => r i ∈ F.tips i) ?_
    intro i hi ih
    by_cases e : i ∈ F.leaves
    · rw [Tree.leaf_tips e,mem_singleton]
      unfold r; rw [←hf _ hi]; unfold g; rw [d.empty _ e]; rfl
    have b := Tree.mem_branch.mpr ⟨hi,e⟩
    obtain ⟨j,hj,eq,_⟩ := choose b
    rw [show r i = r j from eq]
    exact (Tree.child_tips b).sub hj (ih _ hj)
  · intro i hi
    obtain ⟨j,hj,eq,_⟩ := choose hi
    exact ⟨j,hj,eq⟩
  · intro i hi j hj ne
    have b : i ∈ F.branch := Tree.mem_branch.mpr ⟨hi,fun t => by
      rw [(Tree.mem_leaf.mp t).2] at hj; exact notMem_empty _ hj⟩
    obtain ⟨x,hx,eq,big⟩ := choose b
    have h := two_children hi hj hx (fun e => ne (e.symm ▸ eq.symm))
    have := big _ hj; omega
  · have computed : RealizesAt n (tags n l) F.I f :=
      o.postorder sm (fun i hi _ h => (count_eq (d.child_order hi) h).trans (hf i hi))
    intro i hi
    have eq : tag F r i = f i := Prod.ext (first _ hi).symm rfl
    rw [eq]; exact computed _ hi


end
end GM.Owner

