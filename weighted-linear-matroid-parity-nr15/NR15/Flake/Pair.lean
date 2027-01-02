import NR15.Flake.Stroke

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flake


open NR53 NR53.Front NR15.Frost NR15.Ridge NR15.Mouth
variable {F : Type} [Field F] [DecidableEq F] {n u b t k l m d i j H N D : ℕ}
  {z z' w w' : Cabinet F} {v v' : Glass F} {s s' : Guide F} {p : Scale}
  {h h' : Pile F} {f : Mem Bool} {r : Bool} {α : Mem ℕ} {π : Mem ℤ} {A B : Grid F}
  {δ T : ℝ}
variable {Y Y' : Rim.Job F}


structure Similar (Y Y' : Rim.Job F) : Prop where
  head : Y.1 = Y'.1
  p : Y.2.1.1 = Y'.2.1.1
  first : Mirror Y.2.2.1 Y'.2.2.1
  last : Mirror Y.2.1.2 Y'.2.1.2
  rest : Y.2.2.2 = Y'.2.2.2

namespace Similar
variable (a : Similar Y Y')
include a

theorem low : Match (Rim.left Y).2.1 (Rim.left Y').2.1 := ⟨a.first,rfl⟩
theorem high : Match (Rim.here Y) (Rim.here Y') := by
  refine ⟨a.last,?_⟩
  simp only [Rim.here,a.head,a.p,a.last.light]

theorem dropped : Rim.dropped (Rim.left Y) = Rim.dropped (Rim.left Y') := by
  simp only [Rim.dropped,Rim.down,a.low.turn,show (Rim.left Y).1 = (Rim.left Y').1 from
    by simp only [Rim.left,Rim.dimension,a.head],
    show (Rim.left Y).2.2 = (Rim.left Y').2.2 from by simp only [Rim.left,a.rest]]

theorem lifted : Rim.lifted (Rim.right Y) = Rim.lifted (Rim.right Y') := by
  simp only [Rim.lifted,Rim.right,Rim.up,a.high.turn,a.dropped,Rim.dimension,a.head]

theorem draw : Mouth.draw (Rim.canvas Y) = Mouth.draw (Rim.canvas Y') := by
  simp only [Mouth.draw,Rim.canvas,a.lifted,a.head,a.rest,a.high.chart]

theorem rows : Compact.rows Y = Compact.rows Y' := by
  simp only [Compact.rows,a.last.index,a.head]

theorem send : Compact.send Y = Compact.send Y' := by
  rw [Compact.send,Compact.send,a.draw,a.rows]

theorem ready (e : Compact.Ready δ Y N D T) : Compact.Ready δ Y' N D T := by
  have h := a.high
  have u : Match (Rim.right Y).2.1 (Rim.right Y').2.1 := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← a.head,← a.last.dims];exact e.lead
  · rw [← a.head,← a.low.allot];exact e.down
  · rw [← a.head,← u.allot];exact e.up
  · rw [← a.draw];exact e.draw
  · rw [← a.draw,← a.rows];exact e.closed
  · rw [← a.head];exact e.box
  · rw [← a.head,← a.rows];exact e.time
end Similar


end NR15.Flake
