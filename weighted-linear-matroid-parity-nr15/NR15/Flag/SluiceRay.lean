import NR15.Flag.SluiceBound
/-! A local price law gives a valid forward or backward trace. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sluice
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t u v a b r : ℕ} {c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {x : Job F} {y : Ids} {d : Mem (Event F)}

variable (s : Law x n)
include s

theorem Law.ray : Debt.Ray (chart x) n := by
  obtain ⟨q,z⟩ := s.mark
  refine ⟨s.regular,⟨fun t i => q (time x t) ((rows x).2 i),?_,?_⟩,
    s.positive,s.inner,s.width,s.horizontal,s.vertical⟩
  · intro t h i p e
    change t < depth x at h
    have m : pivot x t ≠ (rows x).2 i := fun y => e (s.pin h p y)
    have f := (z _ (pass_lt h)).fixed _ (named p) m
    rcases touch h with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v];exact f
    rw [u,v];exact f.symm
  intro t h i p e
  change t < depth x at h
  change i < (rows x).1 at p
  have m : pivot x t ∈ Tile.names (rows x) := by
    by_contra k
    exact e (silent h p k)
  have l : (here x t).2.2.2 ((rows x).2 i) ≠ 0 := by
    intro w
    apply e
    rw [coef p h]
    simp only [charge,cost,w,neg_zero,ite_self]
  have f := z _ (pass_lt h)
  have w : pivot x t ≠ (rows x).2 i := by
    intro y
    apply l
    rw [← y]
    exact f.diag m
  have a := f.cover m _ (named p) l
  have b : q (time x t) ((rows x).2 i) = q (pass x t) ((rows x).2 i) := by
    rcases touch h with ⟨u,_⟩|⟨u,_⟩
    · rw [u]
    rw [u];exact f.fixed _ (named p) w
  rw [covers h,b]
  simp only [Shear.hit,Bool.and_eq_true,decide_eq_true_eq]
  exact a

end NR15.Flag.Aux.Sluice

