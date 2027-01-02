import NR15.Flag.OrderedAxes

/-! Every local live label decodes uniquely to a legal combination. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR53.Wedge NR53.Skew NR15.Root.Flag NR15.Tier.Tree Finset Submodule Module
open scoped Classical
variable {F I N H C : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [Fintype C] [DecidableEq N] [Fintype N] {A : Wedge.Form F (N → F)}
  {d : Dual F (N → F)} {o : C → H} {stem : H → N} {v : C → N → F}
  {h : I → I} {ρ : I → ℕ} {tip : C → I} {L : I → N → F}
  {a b : Choice o} {S : Finset I}

namespace Axes
variable (c : Axes o h tip)
include c

theorem decode (p : NR15.Root.Path.Choice h id S) :
    ∃ a : Choice o, pins h tip a = S := by
  let W := univ.filter (fun i => tip i ∈ S)
  have unq : Set.InjOn o (↑W : Set C) := by
    intro i g j m e
    have t := (c.same i j).mpr e
    obtain ⟨k,_,_,w⟩ := p _ (mem_filter.mp g).2
    have f : tip i = k := ((w _ rfl).mp (mem_filter.mp g).2).resolve_left (c.leg _)
    have z : tip j = k := ((w _ t.symm).mp (mem_filter.mp m).2).resolve_left (c.diff _ _)
    exact c.one (f.trans z.symm)
  let a : Choice o := ⟨W,unq⟩
  refine ⟨a,?_⟩
  ext i
  rw [mem]
  constructor
  · rintro ⟨j,g,rfl|rfl⟩
    · obtain ⟨_,_,_,u⟩ := p _ (mem_filter.mp g).2
      exact (u _ (c.idem _)).mpr (Or.inl rfl)
    exact (mem_filter.mp g).2
  intro z
  obtain ⟨j,hj,nj,u⟩ := p _ z
  obtain ⟨k,rfl|rfl⟩ := c.full j
  · refine ⟨k,mem_filter.mpr ⟨mem_univ _,(u _ hj).mpr (Or.inr rfl)⟩,?_⟩
    rw [hj]
    exact (u _ rfl).mp z
  exact (nj ((c.idem _).symm.trans hj)).elim

end Axes
end NR15.Flag.Ordered.TF
