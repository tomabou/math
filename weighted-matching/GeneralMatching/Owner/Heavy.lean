import GeneralMatching.Clock.Unfold

/-!
節点の代表。部分木の節点数が最大の子から一葉の番号を引き継ぐ。
代表が変わるたびに部分木の節点数は少なくとも二倍になる。
-/
namespace GM.Owner
open Finset Search
noncomputable section

abbrev Mark := ℕ × Option ℕ

structure Heavy (F : Tree) (r : ℕ → ℕ) : Prop where
  tip : ∀ i ∈ F.I, r i ∈ F.tips i
  trunk : ∀ i ∈ F.branch, ∃ j ∈ F.C i, r i = r j
  twice : ∀ i ∈ F.I, ∀ j ∈ F.C i, r j ≠ r i → 2 * (F.D j).card ≤ (F.D i).card

structure Index (F : Tree) (r : ℕ → ℕ) (p : ℕ → Mark) : Prop extends Heavy F r where
  root : ∀ i ∈ F.R, p (r i) = (i,none)
  jump : ∀ i ∈ F.I, ∀ j ∈ F.C i, r j ≠ r i → p (r j) = (j,some (r i))

variable {F H : Tree} {G : Network} {K : Cycles} {z a b i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes}

namespace Heavy
variable (h : Heavy F r)
include h

theorem leaf (hi : i ∈ F.I) : r i ∈ F.leaves := (Tree.mem_tips.mp (h.tip _ hi)).2
theorem below (hi : i ∈ F.I) : r i ∈ F.D i := (Tree.mem_tips.mp (h.tip _ hi)).1
theorem itself (hi : i ∈ F.leaves) : r i = i := by
  have t := h.tip _ (F.leaves_sub hi)
  rw [Tree.leaf_tips hi,mem_singleton] at t; exact t

theorem separate (hi : i ∈ F.I) (ha : a ∈ F.C i) (hb : b ∈ F.C i) (eq : r a = r b) : a = b :=
  (F.split i hi).uniq ha hb (h.below (F.kids i hi ha)) (eq.symm ▸ h.below (F.kids i hi hb))

theorem disjoint (ha : a ∈ F.R) (hb : b ∈ F.R) (eq : r a = r b) : a = b :=
  F.forest.uniq ha hb (h.below (F.roots ha)) (eq.symm ▸ h.below (F.roots hb))

end Heavy

def head (p : ℕ → Mark) (v : ℕ) := (p v).1
def link (p : ℕ → Mark) (v : ℕ) := (p v).2
def mass (F : Tree) (p : ℕ → Mark) (v : ℕ) := (F.D (head p v)).card

structure Top (F : Tree) (r : ℕ → ℕ) (p : ℕ → Mark) (i : ℕ) : Prop where
  node : head p (r i) ∈ F.I
  contains : i ∈ F.D (head p (r i))
  label : r (head p (r i)) = r i
  spec : (head p (r i) ∈ F.R ∧ link p (r i) = none) ∨
    ∃ j ∈ F.I, head p (r i) ∈ F.C j ∧ r (head p (r i)) ≠ r j ∧ link p (r i) = some (r j)

namespace Index
variable (h : Index F r p)
include h

theorem top (hi : i ∈ F.I) : Top F r p i := by
  refine F.up_induction (P:=fun i => Top F r p i) ?_ ?_ i hi
  · intro j hj
    have a := F.roots hj
    exact ⟨by rw [head,h.root _ hj]; exact a,
        by rw [head,h.root _ hj]; exact F.self j a,by rw [head,h.root _ hj],
        .inl (by rw [head,link,h.root _ hj]; exact ⟨hj,rfl⟩)⟩
  · intro a ha ih b hb
    by_cases e : r b = r a
    · exact ⟨by rw [e]; exact ih.node,
        by rw [e]; exact Tree.descend ih.node ih.contains (Tree.child_in ha hb),
        by rw [e]; exact ih.label,by rw [e]; exact ih.spec⟩
    have eq := h.jump _ ha _ hb e
    have a := F.kids _ ha hb
    refine ⟨by rw [head,eq]; exact a,by rw [head,eq]; exact F.self _ a,by rw [head,eq],
      .inr ?_⟩
    rw [head,link,eq]; exact ⟨_,ha,hb,e,rfl⟩

end Index
end
end GM.Owner

