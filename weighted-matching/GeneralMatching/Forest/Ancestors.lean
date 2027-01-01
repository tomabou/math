import GeneralMatching.Forest.Tree

/-! 子、親、根への道と累積和。 -/
namespace GM.Tree
open Finset
noncomputable section

variable {F : Tree} {i j k a b v : ℕ}

def parent (F : Tree) := Parts.owner F.I F.C
def depth (F : Tree) (i : ℕ) := (F.anc i).card
def height {M : Type} [AddCommMonoid M] (F : Tree) (p : ℕ → M) (i : ℕ) :=
  ∑ a ∈ F.anc i, p a

theorem root_ne (hr : i ∈ F.R) (hj : j ∈ F.I) (hi : i ∈ F.D j) : j = i := by
  have eq := (same hj hi).symm.trans (own hr)
  exact anti (F.roots hr) (eq ▸ located hj) hi

theorem nonroot (hi : i ∈ F.I) (hj : j ∈ F.C i) : j ∉ F.R :=
  fun hr => (child_ne hi hj) (root_ne hr hi (child_in hi hj)).symm

theorem strict_parent (hi : i ∈ F.I) (hj : j ∈ F.C i) (ha : a ∈ F.I)
    (hv : j ∈ F.D a) (ne : a ≠ j) : i ∈ F.D a := by
  rcases chain hi ha (child_in hi hj) hv with ok|lo
  · exact ok
  by_cases e : a = i
  · subst a; exact F.self _ hi
  obtain ⟨k,hk,t⟩ := under hi lo e
  have h := (F.split _ hi).uniq hj hk (F.self _ (F.kids _ hi hj))
    (descend (F.kids _ hi hk) t hv)
  subst k
  exact (ne (anti (F.kids _ hi hj) t hv)).elim

theorem anc_root (hi : i ∈ F.R) : F.anc i = {i} := by
  ext j
  rw [mem_anc,mem_singleton]
  exact ⟨fun h => root_ne hi h.1 h.2,by rintro rfl; exact ⟨F.roots hi,F.self _ (F.roots hi)⟩⟩

theorem not_ancestor (hi : i ∈ F.I) (hj : j ∈ F.C i) : j ∉ F.anc i :=
  fun h => before hi hj (mem_anc.mp h).2

theorem anc_child (hi : i ∈ F.I) (hj : j ∈ F.C i) :
    F.anc j = insert j (F.anc i) := by
  ext k
  rw [mem_insert,mem_anc,mem_anc]
  constructor
  · rintro ⟨hk,hm⟩
    exact or_iff_not_imp_left.mpr fun hne => ⟨hk,strict_parent hi hj hk hm hne⟩
  · rintro (rfl|⟨hk,hm⟩)
    · exact ⟨F.kids _ hi hj,F.self _ (F.kids _ hi hj)⟩
    · exact ⟨hk,descend hk hm (child_in hi hj)⟩

theorem depth_child (hi : i ∈ F.I) (hj : j ∈ F.C i) : F.depth j = F.depth i + 1 := by
  rw [depth,depth,anc_child hi hj,card_insert_of_notMem (not_ancestor hi hj)]

theorem height_root {M : Type} [AddCommMonoid M] (p : ℕ → M) (hi : i ∈ F.R) :
    F.height p i = p i := by rw [height,anc_root hi,sum_singleton]

theorem height_child {M : Type} [AddCommMonoid M] (p : ℕ → M)
    (hi : i ∈ F.I) (hj : j ∈ F.C i) :
    F.height p j = F.height p i + p j := by
  rw [height,height,anc_child hi hj,sum_insert (not_ancestor hi hj),add_comm]

theorem parents (F : Tree) : Parts (F.I \ F.R) F.I F.C := by
  apply Parts.members
  · intro i hi j hj
    exact mem_sdiff.mpr ⟨F.kids _ hi hj,nonroot hi hj⟩
  · intro j hj
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hj
    have has_parent (i) (ha : i ∈ F.I) (hb : j ∈ F.D i) (ne : j ≠ i) :
        ∃ k ∈ F.I, j ∈ F.C k := by
      apply F.down_induction (P:=fun i => j ∈ F.D i → j ≠ i → ∃ k ∈ F.I, j ∈ F.C k) _ i ha hb ne
      intro a h ih hv hw
      obtain ⟨k,hk,t⟩ := under h hv hw
      by_cases e : j = k
      · exact ⟨a,h,e.symm ▸ hk⟩
      · exact ih k hk t e
    exact has_parent _ (F.roots (index hi)) (located hi) (fun e => hn (e.symm ▸ index hi))
  · intro a ha b hb v hv hw
    have h₁ := strict_parent ha hv hb (child_in hb hw) (child_ne hb hw).symm
    have h₂ := strict_parent hb hw ha (child_in ha hv) (child_ne ha hv).symm
    exact anti hb h₁ h₂

theorem parent_eq (hi : i ∈ F.I) (hj : j ∈ F.C i) : F.parent j = i :=
  F.parents.owner_eq hi hj

theorem up (hi : i ∈ F.I) (nr : i ∉ F.R) :
    F.parent i ∈ F.I ∧ i ∈ F.C (F.parent i) := F.parents.pick (mem_sdiff.mpr ⟨hi,nr⟩)

theorem up_induction (F : Tree) {P : ℕ → Prop} (roots : ∀ i ∈ F.R, P i)
    (step : ∀ i ∈ F.I, P i → ∀ j ∈ F.C i, P j) : ∀ i ∈ F.I, P i := by
  suffices ∀ n, ∀ i ∈ F.I, F.depth i = n → P i from fun i hi => this _ i hi rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro i hi rfl
    by_cases hr : i ∈ F.R
    · exact roots _ hr
    obtain ⟨hp,hk⟩ := up hi hr
    have lt : F.depth (F.parent i) < F.depth i := by rw [depth_child hp hk]; omega
    exact step _ hp (ih _ lt _ hp rfl) _ hk

theorem path_induction (hi : i ∈ F.I) {P : ℕ → Prop} (base : P i)
    (step : ∀ j ∈ F.D i, P j → ∀ k ∈ F.C j, P k) : ∀ j ∈ F.D i, P j := by
  have go := F.up_induction (P:=fun j => j ∈ F.D i → P j) (by
    intro j hj hv
    rw [←root_ne hj hi hv]; exact base) (by
    intro j hj ih k hk hv
    by_cases e : i = k
    · rw [←e]; exact base
    have h := strict_parent hj hk hi hv e
    exact step _ h (ih h) _ hk)
  exact fun j hj => go j (F.sub _ hi hj) hj

theorem root_tips (F : Tree) : Parts F.leaves F.R F.tips :=
  F.forest.localize F.leaves_sub

theorem child_tips (hi : i ∈ F.branch) : Parts (F.tips i) (F.C i) F.tips := by
  apply Parts.members
  · intro j hj v hv
    exact mem_tips.mpr ⟨(mem_erase.mp (child_sub (F.branch_sub hi) hj (mem_tips.mp hv).1)).2,
      (mem_tips.mp hv).2⟩
  · intro v hv
    obtain ⟨hd,ht⟩ := mem_tips.mp hv
    obtain ⟨j,hj,hv⟩ := under (F.branch_sub hi) hd (by
      intro he; exact (mem_branch.mp hi).2 (he ▸ ht))
    exact ⟨j,hj,mem_tips.mpr ⟨hv,ht⟩⟩
  · intro j hj k hk v hv hw
    exact (F.split _ (F.branch_sub hi)).uniq hj hk (mem_tips.mp hv).1 (mem_tips.mp hw).1

theorem leaf_tips (hi : i ∈ F.leaves) : F.tips i = {i} := by
  rw [tips,leaf_set hi,inter_eq_left.mpr (singleton_subset_iff.mpr hi)]

theorem tips_present (hi : i ∈ F.I) : (F.tips i).Nonempty := by
  refine F.down_induction (P:=fun i => (F.tips i).Nonempty) ?_ _ hi
  intro j hj ih
  by_cases he : j ∈ F.leaves
  · rw [leaf_tips he]; exact singleton_nonempty _
  have hb := mem_branch.mpr ⟨hj,he⟩
  obtain ⟨k,hk⟩ := branches hb
  exact (ih _ hk).mono ((child_tips hb).sub hk)

end
end GM.Tree
