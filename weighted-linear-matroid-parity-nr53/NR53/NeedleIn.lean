import NR53.RectEarn

/-! Charge every nonzero shear at its target, including simultaneous shears at a single pin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w
open Stages
open Phys Phys.Bands Packing

def injected := univ.filter fun i => w.guide.coeff i ≠ 0

theorem coupled (i : Fin n) (h : w.guide.coeff i ≠ 0) :
    w.guide.stage.level i = 2 ∧ w.guide.stage.pin i ≠ i := by
  constructor
  · apply (w.guide.hot i).mpr
    by_contra g
    exact h (by simp [Guide.coeff,g])
  intro a
  exact h ((congrArg w.guide.coeff a.symm).trans (w.guide.center i))

theorem injected_le : w.injected.card ≤ n := by
  simpa only [Fintype.card_fin] using card_le_univ w.injected

include v in
theorem pay_injected (b : Ordered n x) :
    v.injected.card + w.totalAt ≤ v.totalAt := by
  have r : w.price = evalAt n (hopBack x).1.1.1.2 := w.priced.symm
  have earn (i) (u : v.guide.stage.level i = 2) :=
    Stage.gauge_gain (p:=w.price) (q:=v.price) w.stays (w.arrives.joins v.prefer)
      (fun j y z => by rw [r]; exact v.guide.decrease v.pos y z) u (w.link v b i)
  have gain (i) : w.unitAt i ≤ v.unitAt i := by
    by_cases h : v.guide.stage.level i = 2
    · exact (earn _ h).1
    have y := mt (w.grows v i) h
    rw [unitAt,Stage.gauge,ite_eq_right y]
    exact Nat.zero_le _
  apply Stage.pay_increments w.unitAt v.unitAt id v.injected gain
  intro i h
  have g := (mem_filter.mp h).2
  obtain ⟨hi,ne⟩ := v.coupled i g
  refine ⟨i,rfl,lt_of_le_of_ne (gain i) ?_⟩
  intro eq
  apply (earn i hi).2 eq |>.2 ne
  rw [r]
  exact v.shear_tie i g

end Look
end NR53.Front
