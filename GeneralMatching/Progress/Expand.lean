import GeneralMatching.Progress.Capacity

/-! 各部分木に、そこに割り当てられた P の点を加えて分割する。 -/
namespace GM
open Finset Move
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {R S J B A V T : Nodes}
  {L : ℕ} {x w f : ℕ → ℕ} {c y b r : ℕ → Money} {i j u v e : ℕ}
  {D C : ℕ → Nodes}

theorem Parts.add (h : Parts S J D) (k : Parts T J C) (sep : Disjoint S T) :
    Parts (S∪T) J (fun i => D i ∪ C i) := by
  apply Parts.members (fun i hi => union_subset_union (h.sub hi) (k.sub hi))
  · intro i hi
    rcases mem_union.mp hi with hm|hm
    · obtain ⟨j,hj,hv⟩ := h.mem.mp hm
      exact ⟨j,hj,mem_union_left _ hv⟩
    · obtain ⟨j,hj,hv⟩ := k.mem.mp hm
      exact ⟨j,hj,mem_union_right _ hv⟩
  · intro i hi j hj v hv hw
    rcases mem_union.mp hv with a|a <;> rcases mem_union.mp hw with b|b
    · exact h.uniq hi hj a b
    · exact (disjoint_left.mp sep (h.sub hi a) (k.sub hj b)).elim
    · exact (disjoint_left.mp sep (h.sub hj b) (k.sub hi a)).elim
    · exact k.uniq hi hj a b

theorem Parts.image (h : Parts S J D) (inj : Set.InjOn f S) :
    Parts (S.image f) J (fun i => (D i).image f) := by
  apply Parts.members (fun i hi => image_mono f (h.sub hi))
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj,he⟩ := h.mem.mp hv
    exact ⟨j,hj,mem_image_of_mem _ he⟩
  · intro i hi j hj v hv hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨b,hb,eq⟩ := mem_image.mp hw
    have e := inj (h.sub hj hb) (h.sub hi ha) eq
    exact h.uniq hi hj ha (e ▸ hb)

theorem under_children (hi : i ∈ F.I) (hn : i ∉ J) :
    Parts (under F J i) (F.C i) (under F J) := by
  apply Parts.members
  · intro j hj v hv
    obtain ⟨ht,hu⟩ := mem_under.mp hv
    exact mem_under.mpr ⟨(mem_erase.mp (Tree.child_sub hi hj ht)).2,hu⟩
  · intro v hv
    obtain ⟨ht,hu⟩ := mem_under.mp hv
    obtain ⟨a,ha,k⟩ := Tree.under hi ht (fun he => hn (he ▸ hu))
    exact ⟨a,ha,mem_under.mpr ⟨k,hu⟩⟩
  · intro a ha d hd v hv hw
    exact (F.split _ hi).uniq ha hd (mem_under.mp hv).1 (mem_under.mp hw).1

def expand (F : Tree) (y b r : ℕ → Money) (J : Nodes) (f : ℕ → ℕ) (i : ℕ) :=
  exposed F y b r i ∪ (under F J i).image f

theorem no_up (hi : i ∈ F.I) (h : F.top i ∉ upSet F b) :
    Disjoint (F.D i) (upSet F b) := by
  refine disjoint_left.mpr (fun v hv hu => ?_)
  exact h (((Tree.same hi hv).symm.trans (Tree.own (mem_upSet.mp hu).1)).symm ▸ hu)

namespace Change
variable (h : Change F G K R c y L w b r x)
include h

theorem expanded_roots
    (a : Assign (targets F G L b r x) (upSet F b) (connect F G c y b r) f) :
    Parts (((downSet F G L b x).biUnion (exposed F y b r)) ∪ (targets F G L b r x).image f)
      (downSet F G L b x) (expand F y b r (targets F G L b r x) f) := by
  apply (h.keep.roots.of_subset (down_sub ..)).add (h.all_targets.image a.inj)
  apply disjoint_left.mpr
  intro i hi hv
  obtain ⟨j,hj,hk⟩ := mem_biUnion.mp hi
  have hp := a.image_sub hv
  have eq := Tree.root_ne (mem_upSet.mp hp).1 (F.roots (mem_downSet.mp hj).1)
    (Tree.mem_exposed.mp hk).1
  exact (mem_downSet.mp hj).2.1 (eq.symm ▸ hp)

theorem expanded_kids
    (a : Assign (targets F G L b r x) (upSet F b) (connect F G c y b r) f)
    (hi : i ∈ F.I) (hq : F.top i ∈ downSet F G L b x) (hn : i ∉ targets F G L b r x)
    (gone : i ∉ newcomers F y b r) :
    Parts (expand F y b r (targets F G L b r x) f i) (F.C i)
      (expand F y b r (targets F G L b r x) f) := by
  apply (h.keep.children hi gone).add
    ((under_children hi hn).image (a.inj.mono (under_sub ..)))
  exact Disjoint.mono inter_subset_left (image_mono f (under_sub ..) |>.trans a.image_sub)
    (no_up hi (mem_downSet.mp hq).2.1)

end Change
end
end GM
