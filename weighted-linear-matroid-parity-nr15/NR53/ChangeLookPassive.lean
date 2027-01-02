import NR53.NeedleOut
import NR53.UncutInherit
import NR53.ColdCredit

/-! Each opening root consumes one record of potential, independent of the number of nonzero shears. -/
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

def openingRoots := univ.filter fun i => w.opening (w.parts.ofAxis i) ∧ w.guide.stage.pin i = i
def dueSum := ∑ i, w.due i

theorem root_changed (i : Fin n) (h : Wedge.home w.peel.hubs i ≠ w.guide.stage.pin i) :
    w.guide.stage.pin i ∈ w.openingRoots := by
  have q : w.opening (w.parts.ofAxis i) :=
    by_contra fun b => h (Released.kept w.peel b).1
  have g : w.opening (w.parts.ofAxis (w.parts.hub (w.parts.ofAxis i))) := by
    rw [w.parts.own];exact q
  exact mem_filter.mpr ⟨mem_univ _,g,(w.parts.ofAxis i).property⟩

theorem due_sum_bound :
    w.dueSum ≤ 2*mass n (Phys.Roll.layer x) + n := by
  have b (i : Fin n) (_ : i ∈ univ) : w.due i ≤ 2*scoreAt (Phys.Roll.layer x) i + 1 := by
    unfold due
    split_ifs <;> omega
  simpa only [dueSum,Phys.Reader.Collect.mass,sum_add_distrib,← mul_sum,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using sum_le_sum b

include v in
theorem pay_roots : v.dueSum + w.openingRoots.card ≤ w.dueSum := by
  rw [dueSum,openingRoots,card_filter,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  next g => exact w.due_strict v i g.1 g.2
  rw [Nat.add_zero]
  exact w.due_le v i

end Look
end NR53.Front
