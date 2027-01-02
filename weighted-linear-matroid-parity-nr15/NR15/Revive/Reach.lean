import NR15.Gather.Dispatch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}

namespace Reached
theorem member (h : Reached b D i) : i ∈ rows b := by
  cases h with
  | source x => exact x
  | step _ v => exact sub _ v

theorem witness (h : Reached b D j) (v : j ∈ cols b) :
    ∃ i, Reached b D i ∧ axis b D j i ≠ 0 := by
  cases h with
  | source _ u => exact False.elim (u.not_ge (col.mp v).2)
  | step w _ z => exact ⟨_,w,z⟩

theorem iff {B : Board} {D : Factors F} (j : ℕ) :
    Reached B D j ↔ j ∈ rows B ∧
      (j < sources B ∨ ∃ i, Reached B D i ∧ axis B D j i ≠ 0) := by
  constructor
  · intro h
    exact ⟨h.member,or_iff_not_imp_left.mpr fun u => h.witness (col.mpr ⟨h.member,le_of_not_gt u⟩)⟩
  rintro ⟨v,l|⟨i,h,z⟩⟩
  · exact .source v l
  exact .step h (gate_iff.mp (by by_contra e;exact z (ite_eq_right e))).1 z
end Reached

theorem keep_axis (a : j ∈ cols (keep c mask)) (h : i ∈ rows (keep c mask))
    (u : i ∈ rows c) (v : j ∈ cols c) :
    axis (keep c mask) D' j i = axis c D' j i := by
  have g : gate (keep c mask) j i = gate c j i := by
    rw [Bool.eq_iff_iff];simp only [gate_iff,existsAt_iff,u,v,a,h,true_and]
    rfl
  rw [axis,axis,g];rfl

namespace Settled
variable (z : Settled c D' mask)
include z

theorem row_iff : i ∈ rows (keep c mask) ↔ Reached c D' i := by
  rw [row]
  exact ⟨fun h => (z _).mp h.2,fun h => ⟨(row.mp h.member).1,(z _).mpr h⟩⟩
theorem mem (h : i ∈ rows (keep c mask)) : i ∈ rows c := (z.row_iff.mp h).member
theorem tr (h : i ∈ cols (keep c mask)) : i ∈ cols c :=
  col.mpr ⟨z.mem (sub _ h),(col.mp h).2⟩
theorem eq (a : j ∈ cols (keep c mask)) (h : i ∈ rows (keep c mask)) :
    axis (keep c mask) D' j i = axis c D' j i := keep_axis a h (z.mem h) (z.tr a)
theorem live : Alive (rows (keep c mask)) (cols (keep c mask)) (axis (keep c mask) D') := by
  intro i h
  obtain ⟨k,r,v⟩ := (z.row_iff.mp (sub _ h)).witness (z.tr h)
  exact ⟨k,z.row_iff.mpr r,by rw [z.eq h (z.row_iff.mpr r)];exact v⟩
end Settled


end NR15.Gate
