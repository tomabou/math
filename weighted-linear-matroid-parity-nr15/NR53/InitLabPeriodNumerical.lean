import NR53.InitLabPeriodLocked
import NR53.BranchedReset

/-! A numerical unit consumes two strong-clock ticks. Removing the auxiliary source at the end preserves the pivot and the frozen frames. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
variable {U H : Type} [Fintype U] {B : Family F (Fin n) U} {R : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {μ ρ : Fin n → ℕ}

theorem Locked.copy (v : Locked D t μ ρ x) (a : x.2 = y.2)
    (b : x.1.1.1.1.2.1 = y.1.1.1.1.2.1) : Locked D t μ ρ y := by
  exact ⟨fun i => by rw [← a];exact v.depth i,
    fun i => by rw [← a];exact v.time i,
    fun i => by rw [pointed,← a,← b];exact v.pin i⟩

theorem Locked.move [Fintype H] {z : Depot F}
    (v : Locked D t μ ρ (start z 0)) (p : 0 < D) (w : Stacked R (start z 0) P)
    (u : t + 2*l < D+2) :
    Locked D (t + 2*l) μ ρ (start (moved z l) 0) ∧
    Untouched μ (start z 0) (start (moved z l) 0) := by
  have h : Stacked R (start z l) P :=
    ⟨⟨w.root.data,w.root.pair,w.root.base,w.root.same⟩,w.clean,w.saved⟩
  have b : Locked D t μ ρ (start z l) := v.copy rfl rfl
  obtain ⟨y,e⟩ := b.walk p (Front.walk h) u
  exact ⟨y.copy rfl rfl,e⟩

end NR53.Branched.Rescan.Period
