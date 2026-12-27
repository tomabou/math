import GeneralMatching.Data.Catalog

/-! 部分木、子の集合、根の集合に共通の分割則。 -/
namespace GM
open Finset

structure Parts (S J : Nodes) (F : ℕ → Nodes) : Prop where
  cover : J.biUnion F = S
  sep : (J : Set ℕ).PairwiseDisjoint F

noncomputable section
variable {A B I J K S T : Nodes} {F G : ℕ → Nodes} {i j v : ℕ}

namespace Parts

theorem sub (h : Parts S J F) (hi : i ∈ J) : F i ⊆ S :=
  biUnion_subset.mp h.cover.le i hi

theorem mem (h : Parts S J F) : v ∈ S ↔ ∃ i ∈ J, v ∈ F i :=
  h.cover ▸ mem_biUnion

theorem dis (h : Parts S J F) (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) :
    Disjoint (F i) (F j) := h.sep hi hj ne

theorem uniq (h : Parts S J F) (hi : i ∈ J) (hj : j ∈ J) (hv : v ∈ F i) (hw : v ∈ F j) :
    i = j := by_contra fun ne => disjoint_left.mp (h.dis hi hj ne) hv hw

theorem members (sub : ∀ i ∈ J, F i ⊆ S)
    (has : ∀ i ∈ S, ∃ j ∈ J, i ∈ F j)
    (uniq : ∀ i ∈ J, ∀ j ∈ J, ∀ v ∈ F i, v ∈ F j → i = j) :
    Parts S J F := by
  exact ⟨Subset.antisymm (biUnion_subset.mpr sub) (fun _ hi => mem_biUnion.mpr (has _ hi)),
    fun i hi j hj ne => disjoint_left.mpr (fun _ h1 h2 => ne (uniq _ hi _ hj _ h1 h2))⟩

theorem sum {M : Type} [AddCommMonoid M] (h : Parts S J F) (a : ℕ → M) :
    ∑ i ∈ S, a i = ∑ j ∈ J, ∑ i ∈ F j, a i := by rw [← h.cover,sum_biUnion h.sep]

theorem card (h : Parts S J F) : S.card = ∑ j ∈ J, (F j).card := by
  rw [← h.cover,card_biUnion h.sep]

theorem of_subset (h : Parts S J F) (sub : I ⊆ J) : Parts (I.biUnion F) I F :=
  ⟨rfl,fun _ hi _ hj ne => h.sep (sub hi) (sub hj) ne⟩

theorem bi_sub (h : Parts S J F) (sub : I ⊆ J) : I.biUnion F ⊆ S :=
  biUnion_subset.mpr fun _ hi => h.sub (sub hi)

theorem localize (h : Parts S J F) (sub : A ⊆ S) :
    Parts A J (fun j => F j ∩ A) := by
  apply members (fun _ _ => inter_subset_right)
  · intro i hi
    obtain ⟨j,hj,hv⟩ := h.mem.mp (sub hi)
    exact ⟨_,hj,mem_inter.mpr ⟨hv,hi⟩⟩
  · intro i hi j hj v hv hw
    exact h.uniq hi hj (mem_inter.mp hv).1 (mem_inter.mp hw).1

theorem congr (h : Parts S J F) (eq : ∀ i ∈ J, G i = F i) : Parts S J G := by
  refine ⟨(biUnion_congr rfl eq).trans h.cover,?_⟩
  intro i hi j hj ne
  change Disjoint (G i) (G j)
  rw [eq _ hi,eq _ hj]
  exact h.dis hi hj ne

theorem single (F : ℕ → Nodes) (i : ℕ) : Parts (F i) {i} F :=
  ⟨by simp,by simp⟩

theorem singleton (S : Nodes) : Parts S S (fun i => {i}) := by
  apply members (fun _ hi => singleton_subset_iff.mpr hi)
  · exact fun i hi => ⟨i,hi,mem_singleton_self _⟩
  · exact fun _ _ _ _ _ hi hj => (mem_singleton.mp hi).symm.trans (mem_singleton.mp hj)

theorem group (h : Parts S J F) (k : Parts J I G) :
    Parts S I (fun i => (G i).biUnion F) := by
  refine ⟨by rw [←biUnion_biUnion,k.cover,h.cover],?_⟩
  intro a ha b hb ne
  refine disjoint_left.mpr fun v h₁ h₂ => ?_
  obtain ⟨i,hi,hv⟩ := mem_biUnion.mp h₁
  obtain ⟨j,hj,hw⟩ := mem_biUnion.mp h₂
  have eq := h.uniq (k.sub ha hi) (k.sub hb hj) hv hw
  subst j
  exact ne (k.uniq ha hb hi hj)

theorem union (h : Parts S I F) (k : Parts T J F) (d : Disjoint S T) :
    Parts (S ∪ T) (I ∪ J) F := by
  apply members
  · intro i hi
    exact (mem_union.mp hi).elim
      (fun hv => (h.sub hv).trans subset_union_left)
      (fun hv => (k.sub hv).trans subset_union_right)
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨j,hj,e⟩ := h.mem.mp hi
      exact ⟨_,mem_union_left _ hj,e⟩
    · obtain ⟨j,hj,e⟩ := k.mem.mp hi
      exact ⟨_,mem_union_right _ hj,e⟩
  · intro i hi j hj v hv hw
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact h.uniq hi hj hv hw
    · exact (disjoint_left.mp d (h.sub hi hv) (k.sub hj hw)).elim
    · exact (disjoint_left.mp d (h.sub hj hw) (k.sub hi hv)).elim
    · exact k.uniq hi hj hv hw

/- A representative used only in specifications. Actual representative lookups
are implemented by a charged traversal or a table. -/
open scoped Classical in
def owner (J : Nodes) (F : ℕ → Nodes) (v : ℕ) :=
  if h : ∃ i ∈ J, v ∈ F i then h.choose else 0

theorem pick (h : Parts S J F) (hv : v ∈ S) :
    owner J F v ∈ J ∧ v ∈ F (owner J F v) := by
  unfold owner; rw [dif_pos (h.mem.mp hv)]; exact (h.mem.mp hv).choose_spec

theorem owner_eq (h : Parts S J F) (hi : i ∈ J) (hv : v ∈ F i) : owner J F v = i := by
  obtain ⟨hj,hw⟩ := h.pick (h.sub hi hv)
  exact h.uniq hj hi hw hv

end Parts
end
end GM
