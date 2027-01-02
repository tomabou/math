import NR15.Flag.BeamStep
/-! Backfill dormant rows by their entry values to get a
constant target set for a whole segment. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Beam
open NR53 NR53.Wedge Module NR15.Run NR15.Flag.Ordered
open NR15.Flag.Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {s : Fin N → ℤ} {i j k : Fin N} {u v : ℤ} {T : Set (Fin N)}
    {A B : Fin N → F} {c : Bool}
    {uid : Fin N → ℕ} {row : Ids}
    {φ : Dual F (Fin N → F)}

variable {X Y Z : Surface F N} {e : Sluice.Entry F}


def backfill (X Z : Surface F N) : Surface F N :=
  ⟨Z.dom,fun i => if i ∈ X.dom then X.rate i else Z.rate i,
     fun i => if i ∈ X.dom then X.atRow i else Z.atRow i⟩

theorem Surface.backfilled (t : X.dom ⊆ Z.dom) : X.Agrees (backfill X Z) :=
  ⟨t,fun _ u => ⟨(ite_eq_left u).symm,(ite_eq_left u).symm⟩⟩

theorem Colored.backfill (x : Colored s X) (z : Colored s Z) : Colored s (Beam.backfill X Z) := by
  intro i h
  change solid _ _ (if i ∈ X.dom then X.atRow i else Z.atRow i)
  split
  · exact x i ‹_›
  exact z i h

variable (p : Phase uid X Y e j) (g : Y.Agrees Z)
include p g

theorem Phase.fill : Phase uid (backfill X Z) Z e j := by
  have q : X.dom ⊆ Z.dom := p.dom.symm ▸ g.1
  refine ⟨rfl,q p.hub,p.tip,p.diagonal,fun _ h => p.outside _ (mt (@q _) h),?_,?_,?_⟩
  · intro i _ y
    change Z.rate i = if i ∈ X.dom then X.rate i else Z.rate i
    split
    next h => exact (g.2 i (p.dom ▸ h)).1.symm.trans (p.fixed i h y)
    rfl
  · intro i _ m
    have y : i ∈ X.dom := by by_contra k; exact m (p.outside i k)
    rw [← ((Surface.backfilled q).2 i y).1]
    exact p.range _ y m
  intro i _
  rw [← ((Surface.backfilled q).2 j p.hub).2]
  by_cases m : i ∈ X.dom
  · rw [← ((Surface.backfilled q).2 i m).2]
    exact (g.2 i (p.dom ▸ m)).2.symm.trans (p.value i m)
  rw [p.outside i m,zero_smul,sub_zero]
  exact (ite_eq_right m).symm

end NR15.Flag.Aux.Beam

