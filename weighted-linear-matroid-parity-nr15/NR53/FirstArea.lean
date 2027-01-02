import NR53.FirstWidth

/-! The measured first increment is covered by the same gap and tree-height bounds as the remainder of a digit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phase.Trial
open Finset Snapshot Ordinary Launch
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ} {k : ℕ}

variable (x : Trial F)

theorem cap_tree : x.task.2.1 + 1 ≤ 2*x.task.1.rows := x.initial_size.2

theorem slots :
    let y := askMove x.task
    x.task.1.rows ≤ y.m ∧ y.m ≤ 2*x.task.1.rows ∧ y.size ≤ 2*spanSize x.task.1 ∧
      y.pairs = x.task.1.pairs ∧ y.rows = x.task.1.rows := by
  let u := (Launch.source x.task).1
  obtain ⟨o⟩ := x.starts.source_ok.1.order
  let b := roster u
  have w : 2*b.1.1+b.2.1.1 = x.task.1.rows := o.rows
  have p : b.2.2.1 ≤ x.task.1.pairs := by
    have h := Fintype.card_congr o.free
    rw [Fintype.card_coe,Fintype.card_fin] at h
    have y := card_le_univ (u.1.decode u.2.1)ᶜ
    rw [Fintype.card_fin] at y
    exact h ▸ y
  change x.task.1.rows ≤ rowCount b ∧ rowCount b ≤ 2*x.task.1.rows ∧
    Ordinary.count b ≤ 2*spanSize x.task.1 ∧ _
  refine ⟨?_,?_,?_,rfl,rfl⟩ <;> simp only [spanSize,Ordinary.count,rowCount] <;> omega

end NR53.Phase.Trial
