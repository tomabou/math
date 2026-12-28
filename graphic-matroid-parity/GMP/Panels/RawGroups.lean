import GMP.Panels.ZoneProjection

/-!
# The actual HI groups before filtering by level parity

There is one group per maximal cut and one per direct input pair.
For each group its input labels are exactly a fiber of the map.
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
  {W : Finset (Node n m)}

open Face.Stair Sum
open scoped Classical

noncomputable def peaks :=
  (Finset.range h.family.size).filter (fun i => h.Outer i)

noncomputable def loose :=
  (Finset.univ : Finset (Fin m)).filter (fun p => ¬∃ i, h.Outer i ∧ p ∈ h.pairs i)

abbrev Peak := ↥h.peaks
abbrev Loose := ↥h.loose
abbrev Group := h.Peak ⊕ h.Loose

theorem peak_iff : i ∈ h.peaks ↔ h.Outer i := by
  rw [peaks,mem_filter,mem_range]
  exact and_iff_right_of_imp fun o => o.1.1

theorem peak (J : h.Peak) : h.Outer J.val := h.peak_iff.mp J.property

theorem loose_iff {p : Fin m} : p ∈ h.loose ↔ ¬∃ i, h.Outer i ∧ p ∈ h.pairs i := by
  simp [loose]

theorem outside_pair (p : h.Loose) (hi : h.Outer i) (b : Bool) :
    (.inl (p.val,b) : Node n m) ∉ h.members i :=
  fun m => h.loose_iff.mp p.property ⟨i,hi,(h.mem_pair hi _ b).mpr m⟩

theorem common_top (hi : h.Outer i) (hj : h.Outer j)
    (mi : x ∈ h.members i) (mj : x ∈ h.members j) : i = j :=
  h.same_top hi hj (((h.mem_top hi).mp mi).1.symm.trans ((h.mem_top hj).mp mj).1)

noncomputable def group (p : Fin m) : h.Group :=
  if loose : p ∈ h.loose then .inr ⟨p,loose⟩
  else .inl ⟨(of_not_not (mt h.loose_iff.mpr loose)).choose,
    h.peak_iff.mpr (of_not_not (mt h.loose_iff.mpr loose)).choose_spec.1⟩

theorem group_peak (J : h.Peak) {p : Fin m} :
    h.group p = .inl J ↔ p ∈ h.pairs J.val := by
  by_cases l : p ∈ h.loose
  · rw [group,dite_eq_left l]
    exact iff_of_false (by simp) (fun m => h.loose_iff.mp l ⟨_,h.peak J,m⟩)
  have a := of_not_not (mt h.loose_iff.mpr l)
  obtain ⟨hi,hp⟩ := a.choose_spec
  rw [group,dite_eq_right l,inl.injEq,Subtype.ext_iff]
  change a.choose = J.val ↔ _
  constructor
  · intro e; exact e ▸ hp
  · intro m
    exact h.common_top hi (h.peak J) ((h.mem_pair hi _ false).mp hp)
      ((h.mem_pair (h.peak J) _ false).mp m)

theorem group_loose (p : h.Loose) {q : Fin m} : h.group q = .inr p ↔ q = p.val := by
  by_cases l : q ∈ h.loose
  · rw [group,dite_eq_left l,inr.injEq,Subtype.ext_iff]
  rw [group,dite_eq_right l]
  exact iff_of_false (by simp) (fun e => l (e.symm ▸ p.property))

theorem peak_part (J : h.Peak) (Q : UMP.Selection m) :
    part h.group Q (.inl J) = Q ∩ h.pairs J.val := by
  ext p
  simp [Face.Stair.part,Face.Stair.block,h.group_peak]

theorem loose_part (p : h.Loose) (Q : UMP.Selection m) :
    part h.group Q (.inr p) = Q ∩ {p.val} := by
  ext q
  simp [Face.Stair.part,Face.Stair.block,h.group_loose]

end GMP.Panels.FrozenChart
