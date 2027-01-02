import NR15.Flag.OrderedGuide
import NR15.Tier.Choices

/-! Encode an arm choice as disjoint physical stem/leg pairs.
Unused stars contribute no axes. -/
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

def pins (h : I → I) (tip : C → I) (a : Choice o) :=
  a.val.biUnion (fun i => ({h (tip i),tip i} : Finset I))

structure Axes (o : C → H) (h : I → I) (tip : C → I) : Prop where
  idem : ∀ i, h (h i) = h i
  leg : ∀ i, tip i ≠ h (tip i)
  one : Function.Injective tip
  same : ∀ i j, h (tip i) = h (tip j) ↔ o i = o j
  full : ∀ i, ∃ j, i = tip j ∨ i = h (tip j)

namespace Axes
variable (c : Axes o h tip)
include c

theorem diff (i j : C) : tip i ≠ h (tip j) := by
  intro e
  apply c.leg i
  rw [e,c.idem]

omit c in
theorem mem {x : I} :
    x ∈ pins h tip a ↔ ∃ i ∈ a.val, x = h (tip i) ∨ x = tip i := by simp [pins]

theorem selected (i : C) : tip i ∈ pins h tip a ↔ i ∈ a.val := by
  rw [mem]
  constructor
  · rintro ⟨j,m,n⟩
    exact (c.one (n.resolve_left (c.diff _ _))).symm ▸ m
  exact fun u => ⟨i,u,Or.inr rfl⟩

theorem faithful : Function.Injective (pins h tip (o:=o)) := by
  intro a b e
  apply Subtype.ext
  ext i
  rw [← c.selected,← c.selected,e]

theorem valid (a : Choice o) : NR15.Root.Path.Choice h id (pins h tip a) := by
  intro i p
  obtain ⟨k,r,w⟩ := mem.mp p
  have t : h i = h (tip k) := by rcases w with rfl|rfl; exact c.idem _; rfl
  rw [t]
  refine ⟨tip k,rfl,c.leg _,?_⟩
  intro j z
  rw [mem]
  constructor
  · rintro ⟨u,g,m⟩
    have e : h (tip u) = h (tip k) := by
      rcases m with rfl|rfl
      · rwa [c.idem] at z
      exact z
    exact (a.prop g r ((c.same _ _).mp e)) ▸ m
  exact fun m => ⟨k,r,m⟩

theorem nonempty (a : Choice o) : (pins h tip a).Nonempty ↔ a.val.Nonempty := by
  constructor
  · rintro ⟨i,u⟩
    obtain ⟨j,p,_⟩ := mem.mp u
    exact ⟨j,p⟩
  rintro ⟨i,p⟩
  exact ⟨_,(c.selected i).mpr p⟩

end Axes
end NR15.Flag.Ordered.TF
