import GMP.Panels.FrozenSupport
import GMP.Panels.PfPiece
import UMP.FrozenExposure

/-!
# Tightness of every term and the exposed level

This uses only the cardinalities. In particular the result still
applies to a singular exchange proposal.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

def target (i : ℕ) (Q : UMP.Selection m) := h.base i + (Q ∩ h.pairs i).card

def Exact (D : Finset (Fin n)) (Q : UMP.Selection m) : Prop :=
  D ⊆ h.roots ∧ ∃ r, D.card = 2*r ∧ Q.card = r*(2*k+1)

theorem count_real (hi : i < h.family.size) :
    UMP.Frozen.count (h.members i) (h.support D Q).real = ((Q ∩ h.pairs i).card : ℤ) := by
  have eq : UMP.Frozen.interior (h.members i) (h.support D Q).real = (Q ∩ h.pairs i).image h.pairName := by
    ext e
    rw [UMP.Frozen.interior,mem_filter]
    constructor
    · rintro ⟨mem,f,g⟩
      obtain ⟨p,mp,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨p,mem_inter.mpr ⟨mp,mem_filter.mpr ⟨mem_univ _,f⟩⟩,rfl⟩
    · intro m
      obtain ⟨p,mp,rfl⟩ := mem_image.mp m
      obtain ⟨mq,me⟩ := mem_inter.mp mp
      have inside := (mem_filter.mp me).2
      exact ⟨mem_image_of_mem _ mq,inside,(h.whole hi p).mp inside⟩
  rw [UMP.Frozen.count,eq,card_image_of_injective _ h.pair_injective]

theorem split_cross (hi : i < h.family.size) : Cross (h.members i) (h.tip i,h.bud i) :=
  fun eq => (h.split hi).2.2 (eq.mp (h.split hi).2.1)

theorem zone_eq (hi : i < h.family.size) (sub : D ⊆ h.roots) :
    h.zone i Q = h.members i ∩ (h.support D Q).vertices := by
  ext z
  simp only [zone,support,mem_inter,mem_union]
  apply and_congr_right
  intro hz
  apply (or_iff_left ?_).symm
  rintro m
  obtain ⟨a,ma,rfl⟩ := mem_image.mp m
  exact h.stamps.outside _ (h.frame.date.member hi) _
    (List.mem_toFinset.mpr (setup_layout.roots a (sub ma))) hz

namespace Exact

variable {h} (d : h.Exact D Q)
include d

theorem tight (p : OnSupport t (h.support D Q).vertices M) : h.prices.Tight M := by
  obtain ⟨r,dn,qn⟩ := d.2
  have sz := (h.single_card D Q).trans dn
  have mass : ((h.support D Q).real.card : ℤ) = r * h.prices.d := by
    rw [h.real_card,qn]
    change ((r * (2*k+1) : ℕ) : ℤ) = (r : ℤ) * (2*k+1)
    push_cast
    rfl
  exact ((h.admissible d.1 Q).bound_and_equality p.1 sz
    (fun e m => h.feasible' _ _ (p.2 _ m).1)).2.mp mass

theorem crossing (p : OnSupport t (h.support D Q).vertices M) (hi : h.family.keep k i) :
    boundary (h.members i) M = 1 := (d.tight p).2 _ (h.pos hi)

theorem level (p : OnSupport t (h.support D Q).vertices M) (hi : h.family.keep k i)
    (me : e ∈ M) (c : Cross (h.members i) e) :
    h.level (exposed (h.members i) e) = h.target i Q := by
  have bill := (h.admissible d.1 Q).exposure p.1 (d.tight p) h.laminar (h.pos hi)
    me c (h.split hi.1).1 (h.split_cross hi.1)
  have eq : exposed (h.members i) (h.tip i,h.bud i) = h.tip i :=
    ite_eq_left (h.split hi.1).2.1
  rw [h.price_level,h.price_level,eq,h.count_real hi.1] at bill
  change _ = h.level (h.tip i) + (Q ∩ h.pairs i).card
  exact_mod_cast bill

theorem once (hi : h.family.keep k i) :
    Pf.Once t (h.zone i Q) ((h.support D Q).vertices \ h.members i) := by
  rw [h.zone_eq hi.1 d.1]
  refine ⟨disjoint_left.mpr (fun _ l r => (mem_sdiff.mp r).2 (mem_inter.mp l).1),?_⟩
  intro N m
  have total : (h.members i ∩ (h.support D Q).vertices) ∪
      ((h.support D Q).vertices \ h.members i) = (h.support D Q).vertices := by
    ext z
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  rw [total] at m
  have eq : N.filter (Cross (h.members i ∩ (h.support D Q).vertices)) =
      N.filter (Cross (h.members i)) := by
    apply filter_congr
    intro f mf
    obtain ⟨_,l,r⟩ := m.2 _ mf
    simp [Cross,l,r]
  rw [boundary,eq]
  exact d.crossing m hi

end Exact
end GMP.Panels.FrozenChart
