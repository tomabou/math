import GeneralMatching.Progress.Targets

/-! 指定部分を互いに異なる P へ割り当てるための容量条件。 -/
namespace GM
open Finset Move
noncomputable section
variable {F : Tree} {G : Network} {K : Cycles} {R S J : Nodes} {L : ℕ} {x w : ℕ → ℕ}
  {c y b r : ℕ → Money} {i j u v e : ℕ}

def connect (F : Tree) (G : Network) (c y b r : ℕ → Money) : Link :=
  fun i j => ∃ u ∈ exposed F y b r i, (nextGraph F G y b r).adj (nextEdges F G c y b r) u j

namespace Change
variable (h : Change F G K R c y L w b r x)
include h

theorem on_top (hi : i ∈ upSet F b) (hu : u ∈ F.D i) :
    newTop F (newcomers F y b r) u = i := by
  exact Tree.top_eq (F:=h.keep.prune) (h.up_front hi) hu

theorem target_contact (hi : i ∈ targets F G L b r x) (hu : u ∈ F.D i) (hp : F.top v ∈ upSet F b)
    (he : e ∈ outsideSet F G) (hx : 0 < x e) (a : G.toEnds.joins u e v) :
    connect F G c y b r i (F.top v) := by
  have bd := G.bounds _ (outside_sub F G he)
  obtain ⟨h1,_⟩ := a.both bd
  refine ⟨_,h.target_port hi hu h1,_,h.active_record he hx,?_⟩
  have new := a.rename (newTop F (newcomers F y b r))
  rw [h.on_top hp (Tree.located (a.both (h.ends (outside_sub F G he))).2)] at new
  exact new

theorem supply_to (hs : S ⊆ targets F G L b r x)
    (tr : Trapped (upSet F b) (connect F G c y b r) S J) :
    2*L*S.card ≤ load G.toEnds (outsideSet F G) x (side F J) := by
  have part : Parts (side F S) S F.D :=
    ⟨rfl,fun _ hi _ hj => targets_dis F G L b r x (hs hi) (hs hj)⟩
  have many : 2*L*S.card ≤ flow F G x (side F S) (side F (upSet F b)) := by
    rw [flow_parts part,show 2*L*S.card = ∑ _ ∈ S, 2*L by simp [Nat.mul_comm]]
    exact sum_le_sum fun _ hi => h.target_load (hs hi)
  apply many.trans
  rw [flow_symm]
  apply le_trans _ (traffic.le (T:=side F S))
  apply traffic.restrict
  intro d hd hu hv hx
  have he := mem_darts.mp hd
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hv
  have hp := side_top (up_sub F b) hu
  have t := h.target_contact (hs hi) hm hp he hx (G.toEnds.joins_dart d).symm
  exact ⟨side_of (side_in (up_sub F b) hu) (tr i hi _ hp t),
    mem_biUnion.mpr ⟨i,hi,hm⟩⟩

theorem sent (hj : J ⊆ upSet F b) :
    (∑ j ∈ J, 2*w j) + load G.toEnds (outsideSet F G) x (side F J) = 2*L*J.card := by
  rw [side_volume (hj.trans (up_sub ..)),←sum_add_distrib,
    show 2*L*J.card = ∑ _ ∈ J, 2*L by simp [Nat.mul_comm]]
  exact sum_congr rfl fun _ hi => (add_comm ..).trans
    (h.raise _ (mem_upSet.mp (hj hi)).1 (mem_upSet.mp (hj hi)).2)

theorem target_room :
    Room (targets F G L b r x) (upSet F b) (connect F G c y b r) L w := by
  apply Room.unscale (k:=2) (by decide)
  intro S hs J hj tr
  exact (Nat.add_le_add_left (h.supply_to hs tr) _).trans_eq (h.sent hj)

end Change
end
end GM
