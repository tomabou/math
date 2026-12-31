import NR53.PulseBudget
import NR53.EchoCache
import NR53.SkipClock
import NR53.GaugeDescent

/-! Only the old branch charges and changes to the active parts can force a full scan. Row and column corrections are both paid for separately. -/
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
open EchoCheck
open Phys.Roll Phys.Reader.Collect

def pulseBase := (∑ i, w.due i) + w.guide.stage.hotOnly.credit

theorem pulseBase_le : w.pulseBase ≤
    2*mass n (Phys.Roll.layer x) + 7*n := by
  have b (i : Fin n) (_ : i ∈ univ) : w.due i ≤ 2*scoreAt (Phys.Roll.layer x) i + 1 := by
    unfold due
    split_ifs <;> omega
  have q : ∑ i, w.due i ≤ 2*mass n (Phys.Roll.layer x) + n := by
    simpa only [Phys.Reader.Collect.mass,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one] using sum_le_sum b
  have y := w.guide.stage.hotOnly.bound
  rw [Fintype.card_fin] at y
  unfold pulseBase
  omega

include v
theorem pulseBase_step :
    v.pulseBase ≤ w.pulseBase ∧ (v.pulseBase = w.pulseBase →
      EchoCheck.closed (climb x) = true ∧ v.guide.stage = w.guide.stage) := by
  have r := (Stage.hot_joins w.stays (w.arrives.joins v.prefer)).pay
  have l (i) (_ : i ∈ univ) := w.due_le v i
  have u := sum_le_sum l
  have k := r.1
  unfold pulseBase
  refine ⟨by omega,fun h => ?_⟩
  have z : (∑ i, v.due i) = ∑ i, w.due i := by omega
  have e : v.guide.stage.hotOnly.credit = w.guide.stage.hotOnly.credit := by omega
  have q := Stage.same_ext (r.2 e)
  have b (i) : v.due i = w.due i :=
    le_antisymm (l i (mem_univ _)) (by
      by_contra! u
      exact (sum_lt_sum l ⟨i,mem_univ _,u⟩).ne z)
  have same : v.guide.stage = w.guide.stage := by
    apply Stage.same_ext
    intro i
    by_cases g : v.guide.stage.level i < 2
    · exact w.cold_equal v b i g
    have d : v.guide.stage.level i = 2 := le_antisymm (v.guide.stage.max _) (by omega)
    have k : w.guide.stage.level i = 2 := Stage.hot_level.mp (by
      rw [← q];exact Stage.hot_level.mpr d)
    exact ⟨by simpa only [Stage.hotOnly,d,k,↓reduceIte] using
      congrArg (fun a : Stage (Fin n) => a.pin i) q,d.trans k.symm⟩
  have d : EchoCheck.closed (climb x) = true := by
    apply (closed_iff _).mpr
    intro i a
    let j : Fin n := ⟨i,a.trans_eq w.state.root.data.length⟩
    exact fun f => w.sealed_parts v b _ ((w.flags j).mp f)
  exact ⟨d,same⟩

end Look
end NR53.Front
