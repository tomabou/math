import GeneralMatching.Progress.Expose

/-! 変化のない部分を、指定した接続先を除いて埋める。 -/
namespace GM
open Finset Move
noncomputable section

def still (F : Tree) (G : Network) (L : ℕ) (b : ℕ → Money) (x : ℕ → ℕ) :=
  F.R \ (upSet F b ∪ downSet F G L b x)

variable {F : Tree} {G : Network} {K : Cycles} {R H : Nodes} {L : ℕ} {x : ℕ → ℕ}
  {c y b r : ℕ → Money} {i j a d e u v : ℕ} {ν : Nodes → ℤ}

@[simp] theorem mem_still : i ∈ still F G L b x ↔
    i ∈ F.R ∧ i ∉ upSet F b ∧ i ∉ downSet F G L b x := by
  simp only [still,mem_sdiff,mem_union,not_or]

theorem frozen_steady (hi : i ∈ F.I) (fr : Frozen F r i) (hj : j ∈ F.C i) : steady F r j :=
  fun _ hv => fr _ (mem_erase.mp (Tree.child_sub hi hj hv)).2
    (mem_erase.mp (Tree.child_sub hi hj hv)).1

namespace Change
variable (h : Change F G K R c y L w b r x)
include h

theorem expose_nonempty (hi : i ∈ F.I) (fi : i ∈ F.R ∨ i ∉ newcomers F y b r) :
    (exposed F y b r i).Nonempty := by
  by_cases hn : i ∈ newcomers F y b r
  · have top := h.keep.root hn (fi.resolve_right (not_not.mpr hn))
    exact ⟨i,Tree.mem_exposed.mpr ⟨F.self _ hi,top⟩⟩
  obtain ⟨u,hu⟩ := Tree.tips_present hi
  exact ⟨_,h.keep.above hi (Tree.mem_tips.mp hu).1 (h.keep.tips (Tree.mem_tips.mp hu).2) hn⟩

theorem expose_pairs (hi : i ∈ F.I) (fr : Frozen F r i) (hv : v ∈ exposed F y b r i) :
    Paired (nextGraph F G y b r) (nextEdges F G c y b r) ((exposed F y b r i).erase v) := by
  by_cases hn : i ∈ newcomers F y b r
  · have hf : i = v := h.keep.maximal (Tree.mem_exposed.mp hv).2 hn (Tree.mem_exposed.mp hv).1
    subst i
    have hs := h.keep.stays (Tree.mem_exposed.mp hv).2
    rw [show exposed F y b r v = {v} from hs,erase_singleton]
    exact ⟨[],Pairs.nil _,by simp [OnEdges]⟩
  rw [h.children hi hn fr] at hv ⊢
  have br := h.keep.branch_removed hi hn
  have loop := h.toDesign.lower br
  have cycle : Ring (nextGraph F G y b r).joins (F.C i) (K i) := loop.change
    (fun _ ha _ he _ hd hp => (h.new_branch hi hn ha hd (frozen_steady hi fr ha)
      (frozen_steady hi fr hd) (mem_support.mpr he) hp).2)
  obtain ⟨p,sub⟩ := cycle.pairs hv
  refine ⟨_,p,fun e he => ?_⟩
  obtain ⟨a,ha,d,hd,_,hp⟩ := loop.link (sub he)
  exact (h.new_branch hi hn ha hd (frozen_steady hi fr ha) (frozen_steady hi fr hd)
    (mem_support.mpr (sub he)) hp).1

theorem same_join (sub : R ⊆ G.E) (hi : i ∈ still F G L b x) (hj : j ∈ still F G L b x)
    (ne : i ≠ j) (adj : (upper F G.toEnds).adj R i j) :
    ∃ u ∈ exposed F y b r i, ∃ v ∈ exposed F y b r j,
      (nextGraph F G y b r).adj (nextEdges F G c y b r) u v := by
  obtain ⟨e,he,hr,u,hu,v,hv,a⟩ := h.old_link sub adj ne
  obtain ⟨si,pi,qi⟩ := mem_still.mp hi
  obtain ⟨sj,pj,qj⟩ := mem_still.mp hj
  have old := h.same_edge he hr a (h.unchanged si pi qi hu) (h.unchanged sj pj qj hv)
  have pos := h.over_edge (outside_sub F G he) a
  rw [Tree.top_eq si hu,Tree.top_eq sj hv] at pos
  exact ⟨_,pos.1,_,pos.2,e,old,a.rename _⟩

theorem still_pair (sub : R ⊆ G.E) (bar : Barrier (nextGraph F G y b r)
    (nextEdges F G c y b r) H ν) (hi : i ∈ still F G L b x) (hj : j ∈ still F G L b x)
    (ne : i ≠ j) (adj : (upper F G.toEnds).adj R i j) :
    ν (exposed F y b r i ∪ exposed F y b r j) ≤ 0 := by
  obtain ⟨u,hu,v,hv,a⟩ := h.same_join sub hi hj ne adj
  obtain ⟨si,_,qi⟩ := mem_still.mp hi
  obtain ⟨sj,_,qj⟩ := mem_still.mp hj
  exact bar.bridge (h.keep.roots.dis si sj ne) hu hv a
    (bar.matched (h.expose_pairs (F.roots si) (h.quiet si qi).frozen hu))
    (bar.matched (h.expose_pairs (F.roots sj) (h.quiet sj qj).frozen hv))

end Change
end
end GM
