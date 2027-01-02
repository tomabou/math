import NR15.Root.HighLayout

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Dawn
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Ordinary NR53.Packing
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} (s : 0 ≤ δ) (k : ℕ)
include s

theorem main (t : Stage F) : (high t:ℝ)*(high t)*logFactor t.rows ≤ NR15.Flag.Aux.Epoch.reserve δ k (High.size t) := by
  have l : high t * logFactor t.rows ≤ rank (High.size t) := by
    apply Nat.mul_le_mul_left
    exact (Nat.le_mul_of_pos_left (logFactor t.rows) (by decide : 0<2097152)).trans
      ((Nat.le_mul_of_pos_right _ (stretch_pos t)).trans_eq (sq _).symm)
  rw [mul_assoc,←Nat.cast_mul]
  exact le_trans (mul_le_mul (Nat.cast_le.mpr ((high_le t).trans (wide_total t)))
    (Nat.cast_le.mpr l) (by positivity) (by positivity)) ((base_rate t s k).trans (use_rate t s k))

theorem paid (F : Type) [Field F] [DecidableEq F] :
    Paid F (Stage.input (F:=F)) (fun t => Tier.Study.panel (frame t)) (fun t => NR15.Flag.Aux.Epoch.reserve δ k (High.size t)) := by
  have m : Square (high (F:=F)) (fun t => NR15.Flag.Aux.Epoch.reserve δ k (High.size t)) := by
    refine ⟨high_pos,fun t => le_trans ?_ (main s k t)⟩
    exact le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (logFactor_pos _))
  have q := Range.paid_prep Stage.task m
    (fun t => show t.rows < high t by unfold high;omega)
    (fun t => show t.a.2.2.2.1+1 < high t by have := t.bounds; unfold high;omega)
    (main s k)
  have a : Paid F (Stage.input (F:=F)) Stage.task (fun t : Stage F => NR15.Flag.Aux.Epoch.reserve δ k (High.size t)) :=
    (Stage.pay_task (by norm_num : (0:ℝ) ≤ 3/2) 0).mono (fun t => start_cost t s k)
  exact (a.pair (a.seq q)).seq
    (((pay_panel (by norm_num : (5:ℝ)/4 < 3/2)).grow _ (Prime.allowance (by norm_num) 0)).mono
      (fun t => start_cost t s k))

theorem paid_record :
    Paid F (Stage.input (F:=F)) (fun t => t.record (frame t)) (fun t => NR15.Flag.Aux.Epoch.reserve δ k (High.size t)) := by
  let hide := fun z : Digit.Bare F =>
    ((z.1.1,z.1.2.1,(((Digit.skinData z.1.2.2.1.1.1.1,z.1.2.2.1.1.1.2),z.1.2.2.1.1.2),
      fun _ : ℕ => blankPile F),z.1.2.2.2),z.2)
  have q : Fixed F hide := by unfold hide; circuit
  exact ((Stage.pay_task (by norm_num : (0:ℝ) ≤ 3/2) 0).mono (fun t => start_cost t s k)).pair
    ((paid s k F).thenFixed q (pay_start s k))

end Dawn
end NR15.Root.High
