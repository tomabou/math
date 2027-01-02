import NR15.Roll.Entry

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Returning

open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Shell
open NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {T : I → ℝ} {X : I → Entry F}
  {Q : I → ℕ} {Y : I → Grid F} {R : I → Mem ℕ} {A : I → Marks}
  {a h N M H j : I → ℕ} {δ : ℝ}

variable {n₁ q₁ j₁ a₁ h₁ M₁ N₁ H₁ : ℕ} {x : Entry F}

structure Costs (n q : ℕ) (t : ℝ) : Prop where
  enough : 1 ≤ t
  rows : (n:ℝ) ≤ t
  cols : (q:ℝ) ≤ t
  size : (n:ℝ)*q ≤ t
  small : (q:ℝ)*((q:ℝ)+1) ≤ t
  side : (Ledger.span n : ℝ) ≤ t
  space : (q:ℝ)*(Ledger.span n : ℝ) ≤ t

theorem Costs.of_bounds {R N : ℕ} {t : ℝ}
    (p : 1 ≤ R) (s : n₁ ≤ N) (u : q₁ ≤ 64*n₁) (v : q₁ ≤ R)
    (b : 128 * ((N:ℝ)+1) * R ≤ t) :
    Costs n₁ q₁ t := by
  have a : 1 ≤ 128*(N+1)*R := Nat.mul_pos (by omega) p
  have e : 128*(N+1) ≤ 128*(N+1)*R := Nat.le_mul_of_pos_right _ p
  have y : R ≤ 128*(N+1)*R := Nat.le_mul_of_pos_left _ (by omega)
  have w : Ledger.span n₁ ≤ 128*(N+1) := by unfold Ledger.span; omega
  have x : n₁ ≤ 128*(N+1) := by omega
  constructor <;> refine le_trans ?_ b <;> norm_cast
  · exact x.trans e
  · exact v.trans y
  · exact Nat.mul_le_mul x v
  · rw [mul_comm]; exact Nat.mul_le_mul (by omega) v
  · exact w.trans e
  rw [mul_comm];exact Nat.mul_le_mul w v

namespace Ready
variable (y : Ready N₁ H₁ a₁ h₁ M₁ j₁ x) (d : 0 < δ)
include y d

theorem budget : 1 ≤ Bill δ N₁ H₁ M₁ j₁ ∧
    rollTime δ N₁ H₁ M₁ ≤ Bill δ N₁ H₁ M₁ j₁ ∧
    128 * (((N₁+1:ℕ):ℝ)*(H₁*H₁:ℕ)*((j₁:ℝ)+1)) ≤ Bill δ N₁ H₁ M₁ j₁ := by
  have u : 1 ≤ rollTime δ N₁ H₁ M₁ :=
    (y.bulk.time d).1.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact ⟨u.trans (le_add_of_nonneg_right (by positivity)),le_add_of_nonneg_right (by positivity),
    le_add_of_nonneg_left (zero_le_one.trans u)⟩

theorem estimates : Costs x.length x.series (Bill δ N₁ H₁ M₁ j₁) ∧
    ((x.length+1:ℕ):ℝ)*(H₁*H₁:ℕ)*((j₁:ℝ)+1) ≤ Bill δ N₁ H₁ M₁ j₁ := by
  obtain ⟨_,_,p,_,u,v,_⟩ := y.bulk
  have r := y.panel.positive
  have e := (y.budget d).2.2
  have l : ((N₁+1:ℕ):ℝ)*(H₁*H₁:ℕ) ≤ ((N₁+1:ℕ):ℝ)*(H₁*H₁:ℕ)*((j₁:ℝ)+1) :=
    le_mul_of_one_le_right (by positivity) (by simp)
  constructor
  · apply Costs.of_bounds r p.cols u v
    rw [mul_assoc,← Nat.cast_one (R:=ℝ),← Nat.cast_add]
    exact (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 128)).trans e
  refine le_trans ?_ e
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 128))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.succ_le_succ p.cols)) (by positivity)) (by positivity)

end Ready

end NR53.Wedge.Spin.Deferred.Nested.Returning
