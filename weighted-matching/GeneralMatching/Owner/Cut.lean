import GeneralMatching.Owner.Edit

/-! 代表表から根を取り去る。以前の孫以下の飛び先は変わらない。 -/
namespace GM.Owner
open Finset Search
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {z a b i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes}
open WM
variable {q : Tags} {l : Ports} {p' : Atlas} {y : ℕ → ℝ} {r' : ℕ → ℕ}

variable {t t' : Atlas}

def mode (close : Bool) (n : ℕ) (q : Tags) (z : ℕ) : Mode := (close,z,(sizeAt n q z).2)
def switch (close : Bool) (n : ℕ) (q : Tags) (z : ℕ) (t : Atlas) (l : Ports) :=
  edit n q (mode close n q z) t l

theorem Heavy.cut (h : Heavy F r) (u : Unfold F y z) : Heavy u.tree r := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · rw [Unfold.tree,Tree.Keep.prune_tips]; exact h.tip _ (u.keep.small hi)
  · rw [Unfold.tree,Tree.Keep.prune_branch] at hi
    exact h.trunk i (mem_inter.mp hi).2
  · exact h.twice i (u.keep.small hi)

theorem Tagged.cut (v : Tagged n F r q) (u : Unfold F y z) : Tagged n u.tree r q :=
  RealizesAt.sub v u.keep.small

theorem Index.monitor (h : Index F r p) (u : Unfold F y z) (hi : i ∈ F.I)
    (ne : i ≠ z) (hj : j ∈ F.C i) (key : r j ≠ r i) (hk : k ∈ F.C z) :
    r j ≠ r k := by
  have eq := h.jump _ hi _ hj key
  intro c
  rw [c] at eq
  by_cases e : r k = r z
  · rw [e,h.root _ u.root] at eq; simp at eq
  have eq' := h.jump _ (F.roots u.root) _ hk e
  have jk := congrArg Prod.fst (eq.symm.trans eq')
  change j = k at jk
  subst k
  exact ne ((Tree.parent_eq hi hj).symm.trans (Tree.parent_eq (F.roots u.root) hk))

theorem Stamped.cut_aux (h : Stamped n F r t) (u : Unfold F y z)
    (edit : Edited n r (F.C z) (false,z,r z) t t') (sm : Peel.Short n F.leaves) :
    Stamped n u.tree r t' := by
  change Index F r _ at h
  refine ⟨h.toHeavy.cut u,?_,?_⟩
  · intro i hi
    rw [u.roots] at hi
    rcases mem_union.mp hi with hr|hc
    · obtain ⟨ne,hr⟩ := mem_erase.mp hr
      rw [edit.preserve (sm _ (h.leaf (F.roots hr))),h.root _ hr]
      intro k hk he
      have ok := h.below (F.kids z (F.roots u.root) hk)
      exact ne (F.forest.uniq hr u.root (h.below (F.roots hr))
        (he.symm ▸ (mem_erase.mp (Tree.child_sub (F.roots u.root) hk ok)).2))
    · exact edit.write _ hc
  · intro i hi j hj key
    obtain ⟨ne,hr⟩ := mem_erase.mp hi
    rw [edit.preserve (sm _ (h.leaf (F.kids _ hr hj))) (fun _ => h.monitor u hr ne hj key)]
    exact h.jump _ hr _ hj key

theorem mode_at (v : Tagged n F r q) (hi : i ∈ F.I) (b : Bool) :
    mode b n q i = (b,i,r i) := by
  rw [mode,sizeAt,RealizesAt.lookup v hi]; rfl

theorem Stamped.cut (h : Stamped n F r t) (u : Unfold F y z) (d : Design F G K)
    (v : Tagged n F r q) (sm : Peel.Short n F.leaves) :
    Stamped n u.tree r (switch false n q z t (K z)) := by
  apply h.cut_aux u _ sm
  rw [switch,mode_at v (F.roots u.root)]
  exact fresh_marks (Index.toHeavy h) d v sm (F.roots u.root) _ _

end
end GM.Owner

