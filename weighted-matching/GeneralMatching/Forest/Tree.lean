import GeneralMatching.Forest.Parts

/-!
補題 1. 根付き森の節点の下にある節点集合 D（自分を含む）。
子の部分木が自分以外を分割し、根の部分木が全体を分割する。
-/
namespace GM
open Finset

structure Tree where
  I : Nodes
  R : Nodes
  C : ℕ → Nodes
  D : ℕ → Nodes
  roots : R ⊆ I
  kids : ∀ i ∈ I, C i ⊆ I
  self : ∀ i ∈ I, i ∈ D i
  sub : ∀ i ∈ I, D i ⊆ I
  forest : Parts I R D
  split : ∀ i ∈ I, Parts ((D i).erase i) (C i) D

namespace Tree
noncomputable section
variable {i j k a b v : ℕ} {F : Tree}

def top (F : Tree) : ℕ → ℕ := Parts.owner F.R F.D
def anc (F : Tree) (i : ℕ) := F.I.filter fun j => i ∈ F.D j
def leaves (F : Tree) := F.I.filter fun i => F.C i = ∅
def branch (F : Tree) := F.I \ F.leaves
def tips (F : Tree) (i : ℕ) := F.D i ∩ F.leaves

theorem isolated (S : Nodes) : ∃ F : Tree, F.I = S ∧ F.R = S ∧ F.leaves = S ∧
    (∀ i, F.C i = ∅) ∧ ∀ i, F.D i = {i} := by
  let F : Tree := ⟨S,S,fun _ => ∅,fun i => {i},Subset.rfl,fun _ _ => empty_subset _,
    fun _ _ => mem_singleton_self _,fun _ h => singleton_subset_iff.mpr h,Parts.singleton S,
    fun _ _ => ⟨by simp,by simp⟩⟩
  exact ⟨F,rfl,rfl,by simp [leaves,F],fun _ => rfl,fun _ => rfl⟩

@[simp] theorem mem_anc : j ∈ F.anc i ↔ j ∈ F.I ∧ i ∈ F.D j := mem_filter
@[simp] theorem mem_leaf : i ∈ F.leaves ↔ i ∈ F.I ∧ F.C i = ∅ := mem_filter
@[simp] theorem mem_branch : i ∈ F.branch ↔ i ∈ F.I ∧ i ∉ F.leaves := mem_sdiff
@[simp] theorem mem_tips : j ∈ F.tips i ↔ j ∈ F.D i ∧ j ∈ F.leaves := mem_inter

theorem leaves_sub (F : Tree) : F.leaves ⊆ F.I := filter_subset _ _
theorem branch_sub (F : Tree) : F.branch ⊆ F.I := sdiff_subset
theorem branches (hi : i ∈ F.branch) : (F.C i).Nonempty := by
  obtain ⟨ha,hb⟩ := mem_branch.mp hi
  exact nonempty_iff_ne_empty.mpr fun he => hb (mem_leaf.mpr ⟨ha,he⟩)

theorem leaf_set (hi : i ∈ F.leaves) : F.D i = {i} := by
  obtain ⟨h,e⟩ := mem_leaf.mp hi
  have eq := (F.split _ h).cover
  simp only [e,Finset.biUnion_empty] at eq
  exact eq_singleton_iff_unique_mem.mpr ⟨F.self _ h,fun j hj =>
    by_contra fun hn => notMem_empty _ (eq.symm ▸ mem_erase.mpr ⟨hn,hj⟩)⟩

theorem index (hi : i ∈ F.I) : F.top i ∈ F.R := (F.forest.pick hi).1
theorem located (hi : i ∈ F.I) : i ∈ F.D (F.top i) := (F.forest.pick hi).2
theorem top_eq (ha : a ∈ F.R) (hi : i ∈ F.D a) : F.top i = a := F.forest.owner_eq ha hi
theorem own (ha : a ∈ F.R) : F.top a = a := top_eq ha (F.self _ (F.roots ha))

theorem child_sub (hi : i ∈ F.I) (hj : j ∈ F.C i) : F.D j ⊆ (F.D i).erase i :=
  (F.split _ hi).sub hj
theorem child_in (hi : i ∈ F.I) (hj : j ∈ F.C i) : j ∈ F.D i :=
  (mem_erase.mp (child_sub hi hj (F.self _ (F.kids _ hi hj)))).2
theorem child_ne (hi : i ∈ F.I) (hj : j ∈ F.C i) : j ≠ i :=
  (mem_erase.mp (child_sub hi hj (F.self _ (F.kids _ hi hj)))).1
theorem before (hi : i ∈ F.I) (hj : j ∈ F.C i) : i ∉ F.D j :=
  fun h => notMem_erase _ _ (child_sub hi hj h)
theorem less (hi : i ∈ F.I) (hj : j ∈ F.C i) : (F.D j).card < (F.D i).card :=
  card_lt_card ⟨(child_sub hi hj).trans (erase_subset ..),fun h => before hi hj (h (F.self _ hi))⟩

theorem under (hi : i ∈ F.I) (hv : v ∈ F.D i) (ne : v ≠ i) :
    ∃ j ∈ F.C i, v ∈ F.D j := (F.split i hi).mem.mp (mem_erase.mpr ⟨ne,hv⟩)

theorem down_induction (F : Tree) {P : ℕ → Prop}
    (step : ∀ i ∈ F.I, (∀ j ∈ F.C i, P j) → P i) : ∀ i ∈ F.I, P i := by
  suffices ∀ n, ∀ i ∈ F.I, (F.D i).card = n → P i from fun i hi => this _ i hi rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro i hi rfl
    exact step i hi (fun j hj => ih _ (less hi hj) _ (F.kids _ hi hj) rfl)

theorem descend (hi : i ∈ F.I) (hj : j ∈ F.D i) : F.D j ⊆ F.D i := by
  refine F.down_induction (P:=fun i => ∀ j ∈ F.D i, F.D j ⊆ F.D i) ?_ i hi j hj
  intro a ha ih b hb
  by_cases he : b = a
  · subst b; exact Subset.rfl
  obtain ⟨k,hk,t⟩ := under ha hb he
  exact (ih _ hk _ t).trans ((child_sub ha hk).trans (erase_subset ..))

theorem strict (hi : i ∈ F.I) (hj : j ∈ F.D i) (ne : j ≠ i) : F.D j ⊂ F.D i := by
  obtain ⟨k,hk,h⟩ := under hi hj ne
  have sub : F.D j ⊆ (F.D i).erase i := (descend (F.kids _ hi hk) h).trans (child_sub hi hk)
  exact ⟨descend hi hj,fun ho => notMem_erase _ _ (sub (ho (F.self _ hi)))⟩

theorem anti (hi : i ∈ F.I) (h : j ∈ F.D i) (e : i ∈ F.D j) : j = i :=
  by_contra fun ne => (strict hi h ne).2 (descend (F.sub _ hi h) e)

theorem same (hi : i ∈ F.I) (hv : v ∈ F.D i) : F.top v = F.top i :=
  top_eq (index hi) (descend (F.roots (index hi)) (located hi) hv)

theorem chain_in (hi : i ∈ F.I) (ha : a ∈ F.D i) (hb : b ∈ F.D i)
    (hv : v ∈ F.D a) (hw : v ∈ F.D b) : a ∈ F.D b ∨ b ∈ F.D a := by
  let P := fun i => ∀ a ∈ F.D i, ∀ b ∈ F.D i, a ∈ F.D b ∨ b ∈ F.D a ∨ Disjoint (F.D a) (F.D b)
  have step (i) (hi : i ∈ F.I) (ih : ∀ j ∈ F.C i, P j) : P i := by
    intro a ha b hb
    by_cases he : a = i
    · rw [he]; exact .inr (.inl hb)
    by_cases hf : b = i
    · rw [hf]; exact .inl ha
    obtain ⟨j,hj,t⟩ := under hi ha he
    obtain ⟨k,hk,u⟩ := under hi hb hf
    by_cases e : j = k
    · subst k; exact ih _ hj _ t _ u
    · exact .inr (.inr (Disjoint.mono (descend (F.kids _ hi hj) t)
        (descend (F.kids _ hi hk) u) ((F.split _ hi).dis hj hk e)))
  rcases F.down_induction step i hi a ha b hb with h|h|h
  · exact .inl h
  · exact .inr h
  · exact (disjoint_left.mp h hv hw).elim

theorem chain (ha : a ∈ F.I) (hb : b ∈ F.I) (hv : v ∈ F.D a) (hw : v ∈ F.D b) :
    a ∈ F.D b ∨ b ∈ F.D a := by
  have eq := (same ha hv).symm.trans (same hb hw)
  exact chain_in (F.roots (index ha)) (located ha) (eq.symm ▸ located hb) hv hw

theorem disjoint (ha : a ∈ F.I) (hb : b ∈ F.I) (h : a ∉ F.D b) (k : b ∉ F.D a) :
    Disjoint (F.D a) (F.D b) :=
  disjoint_left.mpr fun _ hv hw => (chain ha hb hv hw).elim h k

end
end Tree
end GM
