import GMP.Panels.FrozenAux

/-!
# Supports of the frozen chart and their restrictions to cuts

The support always includes both names of each auxiliary pair.
Its restriction to a cut contains exactly one split pair.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : Finset (Fin m)} {e : Node n m × Node n m}

def surface (_h : FrozenChart G s t k a) (Q : Finset (Fin m)) : Finset (Node n m) :=
  ((Q ×ˢ Finset.univ).image Sum.inl) ∪ t.dummy.biUnion (fun e => {e.1,e.2})

def zone (i : ℕ) (Q : Finset (Fin m)) := h.members i ∩ h.surface Q

def tip (i : ℕ) := (h.family.row i).tip

include h

theorem surface_iff :
    x ∈ h.surface Q ↔ (∃ p ∈ Q, ∃ b, x = .inl (p,b)) ∨ OnDummy t x := by
  simp only [surface,mem_union,mem_image,Prod.exists,mem_product,mem_univ,and_true,
    mem_biUnion,mem_insert,mem_singleton,OnDummy]
  exact or_congr (by
    constructor
    · rintro ⟨p,b,m,rfl⟩
      exact ⟨p,m,b,rfl⟩
    · rintro ⟨p,m,b,rfl⟩
      exact ⟨p,b,m,rfl⟩) Iff.rfl

theorem surface_real {p : Fin m} {b} : .inl (p,b) ∈ h.surface Q ↔ p ∈ Q := by
  rw [h.surface_iff,or_iff_left h.no_real_dummy]
  simp

theorem zone_real (hi : h.Outer i) {p : Fin m} {b} :
    .inl (p,b) ∈ h.zone i Q ↔ p ∈ h.pairs i ∧ p ∈ Q := by
  rw [zone,mem_inter,h.surface_real,h.mem_pair hi p b]

theorem surface_dummy (d : OnDummy t x) : x ∈ h.surface Q :=
  h.surface_iff.mpr (.inr d)

theorem zone_dummy (d : OnDummy t x) : x ∈ h.zone i Q ↔ x ∈ h.members i := by
  rw [zone,mem_inter,and_iff_left (h.surface_dummy d)]

theorem split (hi : i < h.family.size) :
    (h.tip i,h.bud i) ∈ t.dummy ∧ h.tip i ∈ h.members i ∧ h.bud i ∉ h.members i :=
  (h.frame.date.records _ hi).2

theorem tip_zone (hi : i < h.family.size) : h.tip i ∈ h.zone i Q :=
  (h.zone_dummy ⟨_,(h.split hi).1,Or.inl rfl⟩).mpr (h.split hi).2.1

theorem paired (hi : i < h.family.size) (me : e ∈ t.dummy) (diff : e ≠ (h.tip i,h.bud i)) :
    e.1 ∈ h.members i ↔ e.2 ∈ h.members i := by
  obtain ⟨g,mg,mt,off,whole⟩ := h.stamps.split _ (h.frame.date.member hi)
  obtain ⟨mem,it,nb⟩ := h.split hi
  have eq : (h.tip i,h.bud i) = g := by
    by_contra ne
    exact nb ((whole _ mem ne).mp it)
  exact whole _ me (eq ▸ diff)

end GMP.Panels.FrozenChart
