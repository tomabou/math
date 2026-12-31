import NR53.InitLabReadSeal
import NR53.InitLabReadCover

/-! Charge permanent backing copies and all future reads on their actual indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.ReadAudit
variable {F X Y Z R : Type} [Field F] [DecidableEq F] {q b : ℕ}

/-- The finite backing is copied under the incoming tariff. All returned entries
are evaluated on this copy, and every further read fits the outgoing tariff. -/
def Installed (s : Scope.Seal F X) (g : ReadRecipe F R (X × ℕ) Y)
    (q : ℕ) (a : Backing X R) :=
  let e := (Flow.install s g).run q a
  let v := (project s).metered (1+q) (a.1.1,a.2.2.1)
  let r := (copy F X R).metered (1+q) a
  e.ticks = v.2+r.2+4 ∧ e.extra = max q a.2.2.2 ∧
    ∀ i, g.Covered r.1 1 (1+e.extra) (v.1,i) (e.val i)

theorem installed {s : Scope.Seal F X} {g : ReadRecipe F R (X × ℕ) Y} {a : Backing X R}
    (h : ((Flow.install s g).run q a).valid) : Installed s g q a := by
  have h₀ : ∀ j, g.Fits (borrow a) a.2.2.2 (s.copy a.2.2.1 a.1.1,j) := h
  unfold Installed
  rw [project_exact,copy_eq]
  refine ⟨rfl,rfl,fun i => ?_⟩
  have w := ((h₀ i).mono (le_max_right q _)).covered (le_refl 1)
  rw [Nat.mul_one] at w
  exact w

end NR53.ReadAudit
