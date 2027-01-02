import NR53.NeedleIn
import NR53.UncutInherit
import NR53.ColdCredit

/-! Every change of an incoming label, even at a pair without a nonzero coefficient, increases the per-axis gauge at the next stage. -/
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
open Phys.Uncut Phys.Reader.Collect

def relabeled := univ.filter fun i => Wedge.home R i ≠ w.guide.stage.pin i

include v in
theorem pay_labels (b : Ordered n x) :
    v.relabeled.card + w.totalAt ≤ v.totalAt := by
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
  apply Stage.pay_increments w.unitAt v.unitAt id v.relabeled gain
  intro i h
  have d := (mem_filter.mp h).2
  have hot : v.guide.stage.level i = 2 :=
    by_contra fun a => d (already v i a).symm
  refine ⟨i,rfl,lt_of_le_of_ne (gain i) ?_⟩
  intro eq
  have old : w.guide.stage.level i = 2 := by
    by_contra a
    unfold unitAt Stage.gauge at eq
    rw [ite_eq_right a,ite_eq_left hot] at eq
    omega
  exact d (((not_popped w i old).trans (w.stays i old).1.symm).trans ((earn i hot).2 eq).1)

end Look
end NR53.Front
