import NR53.SweepBlocks
import NR53.RoundsBox
import NR53.PulseBudget

/-! Each projected move, including the trial rows and padding for the pending table, fits the digit rectangle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds.Sweep
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
variable {s : State F}
variable {j : ℕ} {u : ℕ} {v : Grid F}
  {A : I → Launch.Task F} {S : I → State F} {B : I → ℕ} {V : I → Grid F}
  {C : ∀ i, Fin (A i).1.pairs → ℤ}
variable {b : ℕ} {Z : I → State F × Phys.Uncut.RankedGrid F} {z : State F × Phys.Uncut.RankedGrid F} {T : I → ℝ}

variable {t : Trial F}
theorem width_range (t : Trial F) :
    t.m ≤ widthAt t.task ^ 3 ∧ widthAt t.task ^ 3 ≤ 12288*t.m := by
  rw [widthAt,← pow_mul,show 4*3=12 by decide]
  have h : t.m ≤ cap t.task := by
    change t.task.1.rows ≤ _
    unfold cap
    omega
  have u := Interval.size (t.starts.pos.trans_le h)
  have l := cap_bound t
  exact ⟨h.trans (Interval.cap _),by omega⟩

theorem block_square (t : Trial F) (s : State F) :
    let u := block (widthAt t.task) t.task s
    u*u ≤ 12288*t.m := by
  intro u
  have h : u ≤ widthAt t.task := (block_bounds (width_pos _)).2
  rw [← pow_two]
  exact (Nat.pow_le_pow_left h 2).trans
    ((Nat.pow_le_pow_right (width_pos _) (by decide : 2 ≤ 3)).trans (width_range t).2)

theorem rectangle (q : Stage t.task (Phase.charges t.j t.a) s j) :
    let z := data t.task s
    let u := block (widthAt t.task) t.task s
    Window.height z u ≤ t.maxRow ∧ Window.columns z u ≤ t.maxSpan ∧
      u*u ≤ t.maxRow := by
  intro z u
  have p : 0 < t.task.1.rows := t.starts.pos
  have a : rows s ≤ 2*t.task.1.rows := q.height.trans t.slots.2.1
  have b : width s ≤ 2*Ordinary.spanSize t.task.1 := q.span.trans t.slots.2.2.1
  have r : t.task.1.rows ≤ Ordinary.spanSize t.task.1 := Nat.le_add_right _ _
  have g : u*u ≤ 12288*t.task.1.rows := block_square t s
  change 20*(rows s+1)+t.task.1.rows+u*u ≤ 40960*t.task.1.rows ∧
    20*(width s+1)+t.task.1.rows+u*u ≤ 40960*Ordinary.spanSize t.task.1 ∧
    u*u ≤ 40960*t.task.1.rows
  omega

end NR53.Branched.Rounds.Sweep
