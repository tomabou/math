import GMP.Local.Junction

/-!
# A single normalization suffices for every step to the junction
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem read_input (read : h.Readable i Q x) : x ∈ h.original Q ∧ x ∈ h.members i := by
  have surf := (mem_inter.mp (h.weight_inside i Q _ read.one)).2
  refine ⟨?_,h.located read.seat⟩
  rcases h.surface_iff.mp surf with u|d
  · exact h.original_iff.mpr u
  exact (h.major_dummy d read.real).elim

theorem factor_input (factor : h.Factor i Q f (some (x,E))) :
    x ∈ h.original Q ∧ x ∈ h.members i := by
  cases factor with
  | single direct => exact ⟨(mem_filter.mp direct).1,(mem_filter.mp direct).2.1.1⟩
  | branch split read =>
    obtain ⟨raw,here⟩ := h.read_input read
    exact ⟨raw,(h.mem_children.mp split.1).2.1.1 here⟩

theorem focus_limit (z : Node n m) {R : Focus n m} (factor : h.Factor j Q f R)
    (sub : h.members j ⊆ h.members i) (C : SignalSpace n m) :
    h.applyFocus z (h.limitTo i C) R = h.applyFocus z C R := by
  rcases R with _|⟨x,E⟩
  · rfl
  rw [applyFocus,applyFocus,limitTo,ite_eq_left (sub (h.factor_input factor).2)]

theorem at_junction (run : Change.Lineage G.matrix s t h.code)
    (lit : h.Illuminated Q) (ok : h.Adjusted i Q (h.level z) y C)
    (path : h.Ending i Q z j) {R : Focus n m} (factor : h.Factor j Q (h.level z) R) :
    h.amount z C = h.applyFocus z C R := by
  induction i using Nat.strong_induction_on generalizing C with
  | h i ih =>
    by_cases same : h.members i ⊆ h.members j
    · obtain rfl : i = j := h.frame.date.distinct ok.keep.1 path.keep.1
        (Subset.antisymm same path.sub)
      exact h.at_finish run lit ok path.mz path.stop factor
    obtain ⟨u,mu,sub⟩ := h.child_of ok.keep path.keep ⟨path.sub,same⟩
    obtain ⟨hu,up,_⟩ := h.mem_children.mp mu
    have busy := h.used_ancestor sub path.busy
    have a := (lit.lit _ ok.keep).witness.target_mono hu up.1 busy
    have b := (lit.lit _ hu).witness.target_mono path.keep sub path.busy
    have eq : h.reaches i Q u := ⟨busy,by have := path.same; omega⟩
    have more : h.Ending u Q z j :=
      ⟨path.keep,sub,path.mz,path.busy,path.same.trans eq.2.symm,path.stop⟩
    rw [h.at_descent run lit ok mu (sub path.mz) eq,
      ih u (h.before ok.keep mu) (ok.next lit mu eq) more,h.focus_limit _ factor sub]

end GMP.Panels.FrozenChart
