import GeneralMatching.Forest.Size

/-! 祖先側から任意個の非葉を開く操作。残した節点では部分木全体が同じ。 -/
namespace GM.Tree
open Finset
noncomputable section

structure Keep (F : Tree) (U : Nodes) : Prop where
  small : U ⊆ F.I
  tips : F.leaves ⊆ U
  closed : ∀ i ∈ U, F.D i ⊆ U

def frontier (F : Tree) (U : Nodes) := U.filter fun i => i ∈ F.R ∨ F.parent i ∉ U
def exposed (F : Tree) (U : Nodes) (i : ℕ) := F.D i ∩ F.frontier U

variable {F : Tree} {U : Nodes} {i j a b v : ℕ}

@[simp] theorem mem_frontier :
    i ∈ F.frontier U ↔ i ∈ U ∧ (i ∈ F.R ∨ F.parent i ∉ U) := mem_filter

@[simp] theorem mem_exposed :
    a ∈ F.exposed U i ↔ a ∈ F.D i ∧ a ∈ F.frontier U := mem_inter

theorem frontier_sub (F : Tree) (U : Nodes) : F.frontier U ⊆ U := filter_subset _ _

namespace Keep

theorem root (_h : Keep F U) (hi : i ∈ U) (hr : i ∈ F.R) : i ∈ F.frontier U :=
  mem_frontier.mpr ⟨hi,.inl hr⟩

theorem maximal (h : Keep F U) (ha : a ∈ F.frontier U) (hb : b ∈ U)
    (he : a ∈ F.D b) : b = a := by
  by_contra hn
  have outside : a ∉ F.R := fun hr => hn (root_ne hr (h.small hb) he)
  have upa := up (h.small (F.frontier_sub U ha)) outside
  exact ((mem_frontier.mp ha).2.resolve_left outside)
    (h.closed b hb (strict_parent upa.1 upa.2 (h.small hb) he hn))

theorem parts (h : Keep F U) : Parts U (F.frontier U) F.D := by
  apply Parts.members (fun i hi => h.closed _ (F.frontier_sub U hi))
  · have cover := F.up_induction (P:=fun v => v ∈ U → ∃ a ∈ F.frontier U, v ∈ F.D a)
      (fun i hi hv => ⟨i,h.root hv hi,F.self _ (h.small hv)⟩) (by
        intro i hi ih j hj hm
        by_cases inside : i ∈ U
        · obtain ⟨a,ha,he⟩ := ih inside
          exact ⟨a,ha,descend (h.small (F.frontier_sub U ha)) he (child_in hi hj)⟩
        · have hf : j ∈ F.frontier U := mem_frontier.mpr ⟨hm,.inr (by rw [parent_eq hi hj]; exact inside)⟩
          exact ⟨j,hf,F.self _ (h.small hm)⟩)
    exact fun i hi => cover i (h.small hi) hi
  · intro a ha b hb v hv hw
    have sa := F.frontier_sub U ha
    have sb := F.frontier_sub U hb
    exact (chain (h.small sa) (h.small sb) hv hw).elim
      (fun e => (h.maximal ha sb e).symm) (h.maximal hb sa)

def prune (h : Keep F U) : Tree where
  I := U
  R := F.frontier U
  C := F.C
  D := F.D
  roots := F.frontier_sub U
  kids := fun _ hi _ hj => h.closed _ hi (child_in (h.small hi) hj)
  self := fun i hi => F.self i (h.small hi)
  sub := h.closed
  forest := h.parts
  split := fun i hi => F.split i (h.small hi)

@[simp] theorem prune_leaves (h : Keep F U) : h.prune.leaves = F.leaves := by
  ext i
  rw [mem_leaf]
  exact ⟨fun hi => mem_leaf.mpr ⟨h.small hi.1,hi.2⟩,fun hi => ⟨h.tips hi,(mem_leaf.mp hi).2⟩⟩

@[simp] theorem prune_tips (h : Keep F U) (i : ℕ) : h.prune.tips i = F.tips i := by
  rw [Tree.tips,prune_leaves]; rfl

@[simp] theorem prune_branch (h : Keep F U) : h.prune.branch = U ∩ F.branch := by
  ext i
  rw [mem_branch,prune_leaves,mem_inter,mem_branch]
  exact ⟨fun hi => ⟨hi.1,h.small hi.1,hi.2⟩,fun hi => ⟨hi.1,hi.2.2⟩⟩

theorem odd (h : Keep F U) (f : OddTree F) : OddTree h.prune := by
  have sub : h.prune.branch ⊆ F.branch := by rw [prune_branch]; exact inter_subset_right
  exact ⟨fun _ hi => f.odd _ (sub hi),fun _ hi => f.large _ (sub hi)⟩

theorem top (h : Keep F U) (hi : i ∈ U) :
    F.top (h.prune.top i) = F.top i :=
  (same (h.small (h.prune.roots (index hi))) (located (F:=h.prune) hi)).symm

theorem roots (h : Keep F U) : Parts (F.frontier U) F.R (F.exposed U) :=
  F.forest.localize ((F.frontier_sub U).trans h.small)

theorem children (_h : Keep F U) (hi : i ∈ F.I) (gone : i ∉ U) :
    Parts (F.exposed U i) (F.C i) (F.exposed U) := by
  apply Parts.members
  · intro j hj v hv
    obtain ⟨hd,hm⟩ := mem_exposed.mp hv
    exact mem_exposed.mpr ⟨(mem_erase.mp (child_sub hi hj hd)).2,hm⟩
  · intro v hv
    obtain ⟨hd,ht⟩ := mem_exposed.mp hv
    obtain ⟨j,hj,hv⟩ := under hi hd (fun e => gone (e ▸ F.frontier_sub U ht))
    exact ⟨j,hj,mem_exposed.mpr ⟨hv,ht⟩⟩
  · intro j hj k hk v hv hw
    exact (F.split _ hi).uniq hj hk (mem_exposed.mp hv).1 (mem_exposed.mp hw).1

theorem stays (h : Keep F U) (hi : i ∈ F.frontier U) : F.exposed U i = {i} := by
  have hv := F.frontier_sub U hi
  ext a
  rw [mem_exposed,mem_singleton]
  exact ⟨fun ha => (h.maximal ha.2 hv ha.1).symm,by rintro rfl; exact ⟨F.self _ (h.small hv),hi⟩⟩

theorem above (h : Keep F U) (hi : i ∈ F.I) (hv : v ∈ F.D i)
    (inU : v ∈ U) (gone : i ∉ U) : h.prune.top v ∈ F.exposed U i := by
  have htop := index (F:=h.prune) inU
  have ha := h.prune.roots htop
  have hb := located (F:=h.prune) inU
  refine mem_exposed.mpr ⟨?_,htop⟩
  exact (chain hi (h.small ha) hv hb).resolve_left fun he => gone (h.closed _ ha he)

end Keep
end
end GM.Tree
