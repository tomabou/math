import NR53.StackRunCell

/-! The interval assumptions for the jump follow from the computed packet and directory; they are not extra promises on the original input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}

open Restart
variable {y : Copy F} {p : Mem ℕ}

def targets (w : Shrink F) (d : Table) (p : Mem ℕ) :=
  tab (fun _ => 0) d.1 (fun k => tab 0 w.width (Runs.Short.position w p k))

def spans (w : Shrink F) (d : Table) (p : Mem ℕ) : Ranges :=
  (d,Runs.Short.grid w d,targets w d p)

theorem targets_at {w : Shrink F} (b : k < d.1) (e : i < w.width) :
    targets w d p k i = Runs.Short.position w p k i := by
  rw [targets,tab_in _ _ b,tab_in _ _ e]

theorem source (q : Runs.Short.Sound y.1 d p) :
    Good (refolded y d).1 (spans y.1 d p) := by
  let w := y.1
  have z := q.valid.blocks
  refine ⟨z,?_,?_,?_⟩
  · intro k b i e
    change k < d.1 at b
    change i < w.width at e
    change cut d k ≤ Runs.Short.grid w d k i ∧ Runs.Short.grid w d k i ≤ cut d (k+1)
    rw [Runs.Short.grid_read b e,q.start_value b e]
    exact ⟨le_max_left _ _,max_le (z.step _ b).le
      (Pages.seen_by (x:=w.order.1) (z.upper b) ⟨i,e⟩)⟩
  · intro k b o l u i e
    dsimp only [spans] at b l u
    change i < w.width at e
    have h := u.trans_le (z.upper b)
    change (w.order.flags o).2.2.2.2 i = true ↔ Runs.Short.grid w d k i ≤ o
    rw [Runs.Short.grid_read b e,← q.entrance b l u e,← Runs.Short.active h e,
      Runs.area_iff h,and_iff_right (show i < w.order.width from e)]
  intro k b o l u i e f
  dsimp only [spans] at b l u
  change i < w.width at e
  have h := u.trans_le (z.upper b)
  change targets w d p k i = o
  rw [targets_at b e]
  change w.order.1.1.2.2 o i - (if decide (i = w.order.pin o) then 1 else 0) ≠ 0 at f
  have a : i ≠ w.order.pin o := by
    intro r
    rw [r,q.valid.unit o h,ite_eq_left (decide_eq_true rfl),sub_self] at f
    exact f rfl
  rw [ite_eq_right (show decide (i = w.order.pin o) ≠ true from fun z => a (of_decide_eq_true z)),
    sub_zero,Runs.Short.sample h e] at f
  exact q.appears b l u e (by rw [← q.fixed_peak b];exact fun t => a (t.trans (z.same k b o l u).symm)) f

theorem from_sheet {y : Sheet F} (g : usable y) :
    Good (handed y).2.1 (spans (component y).1.1 (component y).2.1 (component y).2.2) :=
  source (y:=copy (sent y)) g

end NR53.Branched.Refill.Fast
