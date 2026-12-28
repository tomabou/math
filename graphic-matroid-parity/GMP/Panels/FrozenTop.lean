import GMP.Panels.FrozenChart

/-!
# Every exterior shell is exactly a current block without its bud
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Search.Names GMP.Search.Cuts Finset

variable {n m k i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}

theorem contains (hi : i < h.family.size) :
    ∃ j, h.Outer j ∧ h.members i ⊆ h.members j ∧ h.family.parent (.wall j) = none := by
  let U := (Finset.range h.family.size).filter (fun j => h.members i ⊆ h.members j)
  have ne : U.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,Subset.rfl⟩⟩
  let j := U.max' ne
  obtain ⟨lt,sub⟩ := mem_filter.mp (max'_mem _ ne)
  have jj : j < h.family.size := mem_range.mp lt
  have top : h.family.parent (.wall j) = none := by
    cases e : h.family.parent (.wall j) with
    | none => rfl
    | some u =>
      obtain ⟨l,su,_⟩ := h.frame.date.below (.wall j) jj u e
      have up : u ∈ U := mem_filter.mpr ⟨mem_range.mpr l,Subset.trans sub su⟩
      exact ((h.frame.date.later jj e).not_ge (le_max' _ _ up)).elim
  exact ⟨j,⟨h.frame.date.maximal_positive h.past jj top,
    h.frame.date.no_chain (p := .wall j) jj top⟩,sub,top⟩

theorem top (hi : h.Outer i) : h.family.parent (.wall i) = none := by
  obtain ⟨j,hj,sub,eq⟩ := h.contains hi.1.1
  have tip := (h.frame.date.records i hi.1.1).2.2.1
  exact (h.frame.date.outer_unique hi.1 hj.1 hi.2 hj.2 _ tip (sub tip)).symm ▸ eq

theorem isBlock (hi : h.Outer i) :
    t.block (h.bud i) = h.bud i ∧ h.members i = region t (h.bud i) := by
  obtain ⟨b,self,port⟩ := h.frame.date.all (.wall i) hi.1.1 (h.top hi)
  rcases port with impossible|port
  · cases impossible
  have eq : h.bud i = b := h.frame.date.external _ self _ port
  rw [eq]
  exact ⟨self,(h.frame.date.endpoint b self _ port).2.2⟩

theorem mem_top (hi : h.Outer i) :
    x ∈ h.members i ↔ t.block x = h.bud i ∧ x ≠ h.bud i := by
  rw [(h.isBlock hi).2,mem_region]

theorem outside (hi : h.Outer i) (C : Finset (Node n m)) (g : C ∈ t.cuts) :
    h.bud i ∉ C := by
  obtain ⟨j,hj,rfl⟩ := (h.frame.date.range C).mp g
  exact h.frame.date.outside (h.isBlock hi).1 j hj

theorem pending (hi : h.Outer i) :
    Config.Pending t (h.bud i) ∧ h.base i = (config G.matrix s).height t (t.parent (h.bud i)) := by
  obtain ⟨_,pair,_⟩ := h.frame.date.records i hi.1.1
  obtain ⟨lab,left|⟨_,C,mem,_⟩⟩ := h.stamps.dummy _ pair
  · refine ⟨⟨left.2.1,Bool.eq_false_iff.mpr left.2.2.1⟩,?_⟩
    rw [base,h.labelled lab]
    exact left.2.2.2
  exact (h.outside hi C mem.1 mem.2.2.1).elim

theorem start_le (hi : h.Outer i) : h.base i < k := by
  have a := (h.range hi.1.1 (h.frame.date.records i hi.1.1).2.2.1).1
  rw [(h.frame.date.records i hi.1.1).1] at a
  exact Nat.lt_of_le_of_lt a (h.past _ (h.frame.date.member hi.1.1))

theorem bud_level (hi : h.Outer i) : h.level (h.bud i) = 2*k+1-h.base i := by
  obtain ⟨⟨known,fresh⟩,copy⟩ := h.pending hi
  rw [level,h.positions.level,copy]
  change (Model.Status.price k ((config G.matrix s).status t (h.bud i))).toNat = _
  simp only [Config.status,fresh,known,Bool.false_eq_true,ite_false,ite_true,Model.Status.price]
  omega

theorem height (hi : h.Outer i) :
    GMP.Shell.Layout.height a.positions (2*k+1) (num (h.bud i)) = h.base i := by
  change 2*k+1 - h.level (h.bud i) = h.base i
  rw [h.bud_level hi]
  have := h.start_le hi
  omega

end GMP.Panels.FrozenChart

