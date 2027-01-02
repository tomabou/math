import NR53.FirstArea
import NR53.FirstScale

/-! Common bounds covering tree capacity, the physical and terminal rectangular tables, and the padded order of the ordinary algorithm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phase.Trial
open Finset Snapshot Ordinary Launch
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ} {k : ℕ}
open Packing
variable (x : Trial F)

def maxRow := 40960*x.task.1.rows
def maxSpan := 40960*spanSize x.task.1

def unitArea : ℝ := (x.maxRow:ℝ)*x.maxSpan
def reserveAt (δ : ℝ) := envelope δ x.maxRow x.maxSpan

theorem room :
    let y := askMove x.task
    let b := Forest.spanTree (job x.task).1
    0 < y.m ∧ NR53.Interval.scale (5*y.m) ^ 12 ≤ x.maxRow ∧
    2*y.m+1 ≤ x.maxRow ∧ 12*(y.size+1) ≤ x.maxSpan ∧ 13*y.size ≤ x.maxSpan ∧
    1 ≤ x.maxRow ∧ x.maxRow ≤ x.maxSpan ∧ b ≤ x.maxRow ∧
    15000*x.task.1.rows ≤ x.maxSpan ∧ x.task.1.rows+1 ≤ x.maxRow ∧
    y.pairs+y.rows+y.size+1 ≤ x.maxSpan ∧ 5*y.m+1 ≤ x.maxRow := by
  let y := askMove x.task
  obtain ⟨a,b,c,w,u⟩ := x.slots
  have p := x.starts.pos
  have j : 0 < y.m := p.trans_le a
  have q := NR53.Interval.size (by omega : 0 < 5*y.m)
  have v := x.cap_tree
  have s : Forest.spanTree (job x.task).1 = x.task.1.rows+x.task.2.1+2 := rfl
  dsimp only [maxRow,maxSpan,spanSize,y] at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem rect_le {u v : ℕ} (a : u ≤ x.maxRow) (b : v ≤ x.maxSpan) :
    (v:ℝ)*u ≤ x.unitArea := by
  rw [mul_comm]
  exact mul_le_mul (by exact_mod_cast a) (by exact_mod_cast b) (by positivity) (by positivity)

theorem line_le {v : ℕ} (a : v ≤ x.maxSpan) : (v:ℝ) ≤ x.unitArea := by
  have p := x.room.2.2.2.2.2.1
  simpa using x.rect_le p a

theorem input_le (e : 0 < δ) : x.unitArea ≤ x.reserveAt δ := Launch.covers e x.room.2.2.2.2.2.1

theorem work_le : Forest.unitWork (job x.task) ≤ 4*x.unitArea := by
  let y := askMove x.task
  let b := Forest.spanTree (job x.task).1
  obtain ⟨_,_,l,d,_,_,a,j,_,p,q,_⟩ := x.room
  have b₁ := x.rect_le j (j.trans a)
  have b₂ := x.line_le (by unfold y;omega : y.pairs ≤ x.maxSpan)
  have u : y.size+1 ≤ x.maxSpan := by unfold y;omega
  have b₃ := x.rect_le (by unfold y;omega : y.m+1 ≤ x.maxRow) u
  have b₄ := x.rect_le p u
  change (b:ℝ)*b + y.pairs + (((y.size:ℝ)+1)*((y.m:ℝ)+1) +
    ((y.size:ℝ)+1)*((x.task.1.rows:ℝ)+1)) ≤ _
  push_cast at b₃ b₄
  linarith only [b₁,b₂,b₃,b₄]

end NR53.Phase.Trial
