import GMP.Panels.Unplayed

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

namespace Exact

variable {h} (d : h.Exact D Q)
include d

theorem idle_link (on : OnSupport t (h.support D Q).vertices M)
    (hit : Pf.touch M x y) (mx : x ∈ h.idle Q) : y ∈ h.idle Q := by
  obtain ⟨_,i,hi,off,eq⟩ := h.mem_idle.mp mx
  have one := d.crossing on hi.1
  have forced := h.forced_tip hi.1 off on (h.zone_eq hi.1.1 d.1).symm one
  suffices byBlock : t.block y = h.bud i from h.mem_idle.mpr
    ⟨h.idle_dummy hi off d.1 (Pf.seen on hit).2.2 byBlock,i,hi,off,byBlock⟩
  rw [h.in_block hi]
  rcases (h.in_block hi).mp eq with u|rfl
  · by_cases used : y ∈ h.members i
    · exact .inl used
    let K := h.members i
    let O := (h.support D Q).vertices \ K
    have sep : Disjoint K O := disjoint_sdiff_self_right
    have my : y ∈ O := mem_sdiff.mpr ⟨(Pf.seen on hit).2.2,used⟩
    have b : h.bud i ∈ O := mem_sdiff.mpr ⟨(Pf.seen on forced).2.2,(h.split hi.1.1).2.2⟩
    obtain ⟨e,m,c,r⟩ := Pf.between sep u my hit
    obtain ⟨f,n,v,q⟩ := Pf.between sep (h.split hi.1.1).2.1 b forced
    have same : e = f := card_le_one.mp
      (show (M.filter (Cross (h.members i))).card ≤ 1 by unfold boundary at one; omega)
      e (mem_filter.mpr ⟨m,c⟩) f (mem_filter.mpr ⟨n,v⟩)
    subst e
    have ne : x ≠ h.bud i := fun w => (h.split hi.1.1).2.2 (w ▸ u)
    rcases r with r|r <;> rcases q with q|q <;>
      have pair := r.symm.trans q <;> simp [ne] at pair <;> first | exact .inr pair.2 | exact .inr pair.1
  · have eq := Pf.different on hit (Pf.reverse forced)
    exact .inl (eq.symm ▸ (h.split hi.1.1).2.1)

theorem active_value :
    Pf.value t (h.support D Q).vertices = Pf.value t (h.activeSpace D Q) := by
  have full : h.idle Q ∪ h.activeSpace D Q = (h.support D Q).vertices :=
    union_sdiff_of_subset (h.idle_sub D Q)
  have sep : Disjoint (h.idle Q) (h.activeSpace D Q) := disjoint_sdiff_self_right
  have part : ∀ M, OnSupport t (h.idle Q ∪ h.activeSpace D Q) M →
      ∀ e ∈ M, e.1 ∈ h.idle Q ↔ e.2 ∈ h.idle Q := by
    rw [full]
    intro M on e me
    exact ⟨d.idle_link on (.inl me),d.idle_link on (.inr me)⟩
  rw [← full,Pf.factor sep part,h.idle_one,one_mul]

end Exact
end GMP.Panels.FrozenChart
