import NR15.Tier.StudyStep
/-! The private direction of each old auxiliary pair is isolated
even after arbitrary invertible changes of basis in that pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew Chart Matrix Finset Classical
variable {F : Type} [Field F] {r p h : ℕ}
  {Y : Mat F (r+h+h) (p+h)} {J : Selection p}
  {B : Chart.Form F (p+h)} {U : Change F (p+h)}

theorem row_private (n : Neat Y) (i : Fin h) :
    Y (Fin.natAdd (r+h) i) = axis F (Fin.natAdd p i,true) := by
  funext ⟨j,b⟩
  by_cases c : j = Fin.natAdd p i
  · subst j
    cases b
    · simp [n.blank,axis]
    have e := congrFun (n.last i) (Fin.natAdd (r+h) i)
    simpa [col,axis] using e
  have e : (j,b) ≠ (Fin.natAdd p i,true) := fun y => c (Prod.mk.inj y).1
  rw [axis,Pi.single_eq_of_ne e]
  exact not_ne_iff.mp fun m => c (n.own i j b m)

theorem basis_aux (n : Neat Y)
    (q : Represents (rewriteMat Y U) (withExtra J h) B)
    (i : Fin h) (z : Axis (p+h) → F) :
    U.cov (axis F (Fin.natAdd p i,true)) ⬝ᵥ B *ᵥ z = 0 := by
  have c := q z
  rw [rewrite_mul] at c
  have d := congrFun c (Fin.natAdd (r+h) i)
  rw [mulVec, row_private n,← U.pairing,U.vec.apply_symm_apply] at d
  refine Eq.trans ?_ d
  apply sum_congr rfl
  intro k _
  by_cases e : k.1 = Fin.natAdd p i
  · rw [coeff,e,ite_eq_left (by simp [withExtra] : Fin.natAdd p i ∈ withExtra J h)]
  have s : U.cov (axis F (Fin.natAdd p i,true)) k = 0 := by
    apply U.coGoes
    intro j t
    exact Pi.single_eq_of_ne
      (show j ≠ (Fin.natAdd p i,true) from fun v => e ((Prod.mk.inj t).1.symm.trans (congrArg Prod.fst v))) _
  rw [s,zero_mul,zero_mul]

theorem isolated (n : Neat Y)
    (q : Represents (rewriteMat Y U) (withExtra J h) B) (a : Alt B) (i : Fin h) :
    ∃ v : Axis (p+h) → F, v ≠ 0 ∧ B *ᵥ v = 0 ∧
      ∀ j, v j ≠ 0 → j.1 = Fin.natAdd p i := by
  refine ⟨U.cov (axis F (Fin.natAdd p i,true)),?_,?_,?_⟩
  · rw [Ne, map_eq_zero_iff _ U.cov.injective]
    intro d
    have e := congrFun d (Fin.natAdd p i,true)
    simp [axis] at e
  · funext j
    rw [← axis_dot (B *ᵥ U.cov (axis F (Fin.natAdd p i,true))) j,a.skew,basis_aux n q,neg_zero]
    rfl
  intro j m
  by_contra c
  apply m
  apply U.coGoes
  intro k e
  exact Pi.single_eq_of_ne
    (show k ≠ (Fin.natAdd p i,true) from fun v =>
      c ((Prod.mk.inj e).1.symm.trans (congrArg Prod.fst v))) _

end NR15.Tier.Study
