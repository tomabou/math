import GeneralMatching.Owner.Cut

/-! 縮約の際も指定した子の代表だけを編集する。 -/
namespace GM.Owner
open Finset Search
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {z a b i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes}
open WM
variable {q : Tags} {l : Ports} {p' : Atlas} {y : ℕ → ℝ} {r' : ℕ → ℕ}

variable {t t' : Atlas}

theorem Stamped.merge (c : Crown F G y S z l) (h : Stamped n F r t)
    (a : Expanded F c.fold.grow r r') (ed : Edited n r' S (true,z,r' z) t t')
    (sm : Peel.Short n F.leaves) :
    Stamped n c.fold.grow r' t' := by
  change Index F r _ at h
  have keys (i) (hi : i ∈ S) : r' i = r i := a.fixed i (F.roots (c.sub hi))
  refine ⟨a.heavy,?_,?_⟩
  · intro i hi
    change i ∈ insert z (F.R \ S) at hi
    rcases mem_insert.mp hi with eq|hi
    · subst i
      have hb : z ∈ c.fold.grow.branch :=
        c.fold.branch.symm ▸ mem_union_right _ (c.extra.symm ▸ mem_singleton_self _)
      obtain ⟨j,hj,e⟩ := a.heavy.trunk _ hb
      rw [c.children] at hj
      rw [e,ed.write _ hj]
      simp [mark,e]
    · obtain ⟨hr,ne⟩ := mem_sdiff.mp hi
      have hv := F.roots hr
      rw [ed.preserve (by rw [a.fixed _ hv]; exact sm _ (h.leaf hv)),a.fixed _ hv,h.root _ hr]
      intro j hj eq
      rw [keys _ hj,a.fixed _ hv] at eq
      exact ne ((h.disjoint hr (c.sub hj) eq).symm ▸ hj)
  · intro i hi j hj ne
    rw [c.nodes] at hi
    rcases mem_insert.mp hi with eq|hi
    · subst i
      rw [c.children] at hj
      rw [ed.write _ hj]; simp [mark,ne]
    · rw [show c.fold.grow.C i = F.C i from c.fold.child_eq hi] at hj
      have v := F.kids _ hi hj
      rw [a.fixed _ v,a.fixed _ hi] at ne
      have ht := h.jump _ hi _ hj ne
      rw [ed.preserve (by rw [a.fixed _ v]; exact sm _ (h.leaf v)),a.fixed _ v,a.fixed _ hi,ht]
      intro u hu eq
      rw [keys _ hu,a.fixed _ v] at eq
      rw [eq,h.root _ (c.sub hu)] at ht; simp at ht

theorem Stamped.join (c : Crown F G y S z l) (d : Sound F G K y) (h : Stamped n F r t)
    (a : Expanded F c.fold.grow r r') (q' : Tagged n c.fold.grow r' q)
    (sm : Peel.Short n F.leaves) :
    Stamped n c.fold.grow r' (switch true n q z t l) := by
  have hz : z ∈ c.fold.grow.I := c.nodes.symm ▸ mem_insert_self ..
  have hs : Peel.Short n c.fold.grow.leaves := by rw [c.fold.leaves]; exact sm
  have ed := fresh_marks a.heavy (c.sound d).toDesign q' hs hz (true,z,r' z) t
  rw [makeCycle,if_pos rfl,c.children] at ed
  rw [switch,mode_at q' hz]
  exact h.merge c a ed sm

end
end GM.Owner

