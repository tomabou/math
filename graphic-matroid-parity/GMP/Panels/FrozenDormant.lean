import GMP.Panels.FrozenVacant

/-!
# The split tip of a vacant descendant must use its bud

In particular the parent's cofactor vanishes at that bud, even
if the bud itself lies at the projected level.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

theorem outside_tip (hi : h.family.keep k i) (mx : x ∈ h.members i)
    (ext : y ∉ h.members i) (adj : Adj t.A x y) (tip : h.isTip x) :
    x = h.tip i ∧ y = h.bud i := by
  obtain ⟨d,md,rfl⟩ := tip
  have ey := (h.walls.fence _ (h.frame.date.member hi.1) d md mx y adj).resolve_left ext
  obtain rfl : d = (h.tip i,h.bud i) := by
    by_contra ne
    exact ext (ey.symm ▸ (h.paired hi.1 md ne).mp mx)
  exact ⟨rfl,ey⟩

theorem empty_exit (hi : h.family.keep k i) (off : ¬h.used Q i)
    (ext : y ∉ h.members i) (adj : Adj t.A x y) (nz : h.weight i Q x ≠ 0) :
    x = h.tip i ∧ y = h.bud i := by
  obtain ⟨mx,M,on⟩ := Pf.exposed nz
  exact h.outside_tip hi (mem_inter.mp mx).1 ext adj (h.empty_tip hi off mx on)

theorem forced_tip {X : Finset (Node n m)} (hi : h.family.keep k i) (off : ¬h.used Q i)
    (on : OnSupport t X M) (inter : h.members i ∩ X = h.zone i Q)
    (one : boundary (h.members i) M = 1) : Pf.touch M (h.tip i) (h.bud i) := by
  obtain ⟨e,eq⟩ := Pf.crossing one
  obtain ⟨me,cr⟩ := mem_filter.mp (show e ∈ M.filter (Cross (h.members i)) by simp [eq])
  obtain ⟨mx,N,g⟩ := Pf.extract on one me cr
  rw [inter] at mx g
  have tip := h.empty_tip hi off mx g
  by_cases l : e.1 ∈ h.members i
  · have r : e.2 ∉ h.members i := fun b => cr (iff_of_true l b)
    rw [exposed,ite_eq_left l] at tip
    obtain ⟨ex,ey⟩ := h.outside_tip hi l r (.inl (on.2 _ me).1) tip
    rw [← ex,← ey]
    exact .inl me
  · have r : e.2 ∈ h.members i := of_not_not (fun b => cr (iff_of_false l b))
    rw [exposed,ite_eq_right l] at tip
    obtain ⟨ex,ey⟩ := h.outside_tip hi r l (.inr (on.2 _ me).1) tip
    rw [← ex,← ey]
    exact .inr me

theorem dormant (hi : h.family.keep k i) (hj : h.family.keep k j)
    (sub : h.members j ⊆ h.members i) (off : ¬h.used Q j) :
    h.projected i Q (h.bud j) = 0 := by
  by_contra nz
  obtain ⟨level,m,n⟩ := h.projection nz
  obtain ⟨_,M,on⟩ := Pf.exposed n
  have p := h.paid_of_term hi m on level
  have one := p.crossings _ (h.pos hj) sub
  have away := (h.split hj.1).2.2
  rw [UMP.Frozen.hit,ite_eq_right away,add_zero] at one
  have eq : h.members j ∩ (h.zone i Q).erase (h.bud j) = h.zone j Q := by
    rw [← h.local_inter sub]
    ext z
    have imp : z ∈ h.members j → z ≠ h.bud j := fun m e => away (e ▸ m)
    simp only [mem_inter,mem_erase]
    tauto
  have a := h.forced_tip hj off on eq one
  exact notMem_erase _ _ (Pf.seen on a).2.2

end GMP.Panels.FrozenChart
