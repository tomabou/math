import GeneralMatching.Forest.Open

/-!
複数の互いに素な奇閉路を同時に縮める。縮めない根は一元集合として分割に含む。
新しい節点の番号は現在使っている番号と異なればよい。
-/
namespace GM.Tree
open Finset
noncomputable section

structure Fold (F : Tree) where
  B : Nodes
  block : ℕ → Nodes
  parts : Parts F.R B block
  single : ∀ i ∈ B, i ∈ F.I → block i = {i}
  odd : ∀ i ∈ B, i ∉ F.I → Odd (block i).card
  large : ∀ i ∈ B, i ∉ F.I → 3 ≤ (block i).card

namespace Fold
variable {F : Tree} (P : Fold F) {i j k a b v : ℕ}

def fresh := P.B \ F.I
def family (i : ℕ) := (P.block i).biUnion F.D
def down (i : ℕ) := if i ∈ F.I then F.D i else insert i (P.family i)
def children (i : ℕ) := if i ∈ F.I then F.C i else P.block i
def group (i : ℕ) := Parts.owner P.B P.block i

theorem member (hi : i ∈ F.R) : P.group i ∈ P.B ∧ i ∈ P.block (P.group i) := P.parts.pick hi
theorem group_eq (hj : j ∈ P.B) (hi : i ∈ P.block j) : P.group i = j :=
  P.parts.owner_eq hj hi

theorem groups : Parts F.I P.B P.family := F.forest.group P.parts

theorem inside (hi : i ∈ P.B) (ho : i ∈ F.I) : P.family i = F.D i := by
  simp [family,P.single i hi ho]

theorem in_down (hi : i ∈ P.B) : v ∈ P.down i ↔ v = i ∨ v ∈ P.family i := by
  rw [down]
  split
  · next ho =>
    rw [P.inside hi ho]
    exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ F.self _ ho) id⟩
  · exact mem_insert

theorem roots_split : Parts (F.I ∪ P.B) P.B P.down := by
  apply Parts.members
  · intro i hi v hv
    rw [P.in_down hi] at hv
    exact hv.elim (fun e => mem_union_right _ (e.symm ▸ hi))
      (fun h => mem_union_left _ (P.groups.sub hi h))
  · intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨i,hi,t⟩ := P.groups.mem.mp h
      exact ⟨_,hi,(P.in_down hi).mpr (.inr t)⟩
    · exact ⟨_,h,(P.in_down h).mpr (.inl rfl)⟩
  · intro i hi j hj v a b
    have within (k) (hk : k ∈ P.B) (he : v ∈ P.down k) (hv : v ∈ F.I) :
        v ∈ P.family k := by
      rcases (P.in_down hk).mp he with e|inside
      · subst k; rw [P.inside hk hv]; exact F.self _ hv
      · exact inside
    by_cases hv : v ∈ F.I
    · exact P.groups.uniq hi hj (within _ hi a hv) (within _ hj b hv)
    · exact ((P.in_down hi).mp a |>.resolve_right (fun e => hv (P.groups.sub hi e))).symm.trans
        ((P.in_down hj).mp b |>.resolve_right (fun e => hv (P.groups.sub hj e)))

theorem downeq (hi : i ∈ F.I) : P.down i = F.D i := if_pos hi
theorem child_eq (hi : i ∈ F.I) : P.children i = F.C i := if_pos hi

theorem new_part (hi : i ∈ P.B) (hn : i ∉ F.I) :
    Parts ((P.down i).erase i) (P.children i) P.down := by
  have no : i ∉ P.family i := fun h => hn (P.groups.sub hi h)
  rw [down,children,if_neg hn,if_neg hn,erase_insert no]
  exact (F.forest.of_subset (P.parts.sub hi)).congr
    (fun j hj => P.downeq (F.roots (P.parts.sub hi hj)))

def grow : Tree where
  I := F.I ∪ P.B
  R := P.B
  D := P.down
  C := P.children
  roots := subset_union_right
  self := by
    intro i hi
    unfold down
    split
    · next h => exact F.self _ h
    · exact mem_insert_self ..
  sub := by
    intro i hi
    by_cases h : i ∈ F.I
    · rw [P.downeq h]; exact (F.sub _ h).trans subset_union_left
    · exact P.roots_split.sub ((mem_union.mp hi).resolve_left h)
  kids := by
    intro i hi
    by_cases h : i ∈ F.I
    · rw [P.child_eq h]; exact (F.kids _ h).trans subset_union_left
    · rw [children,if_neg h]
      exact ((P.parts.sub ((mem_union.mp hi).resolve_left h)).trans F.roots).trans subset_union_left
  forest := P.roots_split
  split := by
    intro i hi
    by_cases h : i ∈ F.I
    · rw [P.downeq h,P.child_eq h]
      exact (F.split _ h).congr fun j hj => P.downeq (F.kids _ h hj)
    · exact P.new_part ((mem_union.mp hi).resolve_left h) h

theorem subset (P : Fold F) : F.I ⊆ P.grow.I := subset_union_left

@[simp] theorem leaves (P : Fold F) : P.grow.leaves = F.leaves := by
  ext i
  rw [mem_leaf,mem_leaf]
  constructor
  · rintro ⟨hi,e⟩
    change P.children i = ∅ at e
    by_cases h : i ∈ F.I
    · rw [P.child_eq h] at e; exact ⟨h,e⟩
    have lim := P.large i ((mem_union.mp hi).resolve_left h) h
    rw [children,if_neg h] at e; rw [e,card_empty] at lim; omega
  · rintro ⟨h,e⟩
    exact ⟨P.subset h,(P.child_eq h).trans e⟩

theorem branch (P : Fold F) : P.grow.branch = F.branch ∪ P.fresh := by
  ext i
  rw [mem_branch,P.leaves,mem_union,mem_branch,fresh,mem_sdiff]
  change (i ∈ F.I ∪ P.B ∧ _) ↔ _
  rw [mem_union]
  have := fun hi : i ∈ F.leaves => F.leaves_sub hi
  tauto

theorem tips (hi : i ∈ F.I) : P.grow.tips i = F.tips i := by
  rw [Tree.tips,P.leaves,show P.grow.D i = F.D i from P.downeq hi]; rfl

theorem old_roots (hi : i ∈ F.R) : P.grow.top i = P.group i := by
  obtain ⟨ha,hb⟩ := P.member hi
  exact top_eq (F:=P.grow) ha ((P.in_down ha).mpr
    (.inr (mem_biUnion.mpr ⟨i,hb,F.self _ (F.roots hi)⟩)))

theorem at_node (hi : i ∈ F.I) : P.grow.top i = P.group (F.top i) := by
  rw [←P.old_roots (index hi)]
  exact same (P.subset (F.roots (index hi))) (by
    rw [show P.grow.D (F.top i) = _ from P.downeq (F.roots (index hi))]; exact located hi)

end Fold
end
end GM.Tree
