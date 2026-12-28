import GMP.Panels.GridValue

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

namespace Exact
variable {h} (d : h.Exact D Q)
include d

theorem zone_once (hi : h.family.keep k i)
    (on : OnSupport t (h.support D Q).vertices M) : boundary (h.zone i Q) M = 1 := by
  have eq : h.zone i Q ∪ ((h.support D Q).vertices \ h.members i) =
      (h.support D Q).vertices := by
    rw [h.zone_eq hi.1 d.1]
    ext z
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  apply (d.once hi).single
  rwa [eq]

theorem zone_level (hi : h.family.keep k i) (on : OnSupport t (h.support D Q).vertices M)
    (mx : x ∈ h.zone i Q) (my : y ∉ h.zone i Q) (hit : Pf.touch M x y) :
    h.level x = h.target i Q := by
  have l : x ∈ h.members i := (mem_inter.mp mx).1
  have r : y ∉ h.members i := fun n => my (by
    rw [h.zone_eq hi.1 d.1]; exact mem_inter.mpr ⟨n,(Pf.seen on hit).2.2⟩)
  rcases hit with m|m
  · have eq := d.level on hi m (fun c => r (c.mp l))
    rwa [exposed,ite_eq_left l] at eq
  · have eq := d.level on hi m (fun c => r (c.mpr l))
    rwa [exposed,ite_eq_right r] at eq

theorem replaceable (hi : h.family.keep k i) :
    Pf.Replaceable t (h.support D Q).vertices (h.zone i Q) (h.projected i Q) := by
  refine ⟨fun _ nz => (h.projection nz).2.2,?_⟩
  intro W p sub
  have whole : h.zone i Q ∪ W \ h.zone i Q = W := union_sdiff_of_subset sub
  have a : Pf.Once t (h.zone i Q) (W \ h.zone i Q) :=
    ⟨disjoint_sdiff_self_right,fun _ on =>
      p.crossing (whole ▸ on) sub (fun _ m => d.zone_once hi m)⟩
  let P (x) := h.level x = h.target i Q
  have ins : ∀ N, OnSupport t (h.zone i Q ∪ W \ h.zone i Q) N →
      ∀ x ∈ h.zone i Q, ∀ y ∈ W \ h.zone i Q, Pf.touch N x y → P x := by
    rw [whole]
    intro N on x mx y my hit
    obtain ⟨A,b,larger,_⟩ := p.lift on
    exact d.zone_level hi b mx (mem_sdiff.mp my).2 (hit.imp (@larger _) (@larger _))
  have eq := a.project (history_core _ h.ok).bi P ins
  rw [whole] at eq
  rw [eq,sum_filter]
  refine Eq.trans ?_ (sum_subset (subset_univ (h.zone i Q)) ?_)
  · apply sum_congr rfl
    intro x _
    simp only [projected,weight,P,ite_mul,zero_mul]
  · intro x _ out
    have none : h.projected i Q x = 0 := of_not_not (fun n => out (h.projection n).2.1)
    rw [none,zero_mul]

end Exact
end GMP.Panels.FrozenChart
