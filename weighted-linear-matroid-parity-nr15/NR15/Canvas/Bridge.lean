import NR15.Canvas.Result
import NR53.WideLabShortCollect
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Nested NR53.Nested.Grove Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}
variable {H : ι → ℕ}

open NR53.Replace NR53.Replace.Partial NR53.Postorder

theorem ready (s : w.Sound) (u : w.Low h) : Short w h := by
  refine ⟨s,fun i a => ?_⟩
  have b : visits w i = Grove.visits w i := by
    ext j
    simp [visits,Grove.visits,area,a]
  exact b ▸ u i a

def passCharge (s : ℝ) (y : Postorder.Job F) (h : ℕ) :=
  effort y.shape h + invoice y.shape h s

theorem effort_cost (s : ℝ) (y : Postorder.Job F) (d : ℕ) :
    effort y.shape d ≤ passCharge s y d :=
  le_add_of_nonneg_right (by unfold invoice solveCost Grove.overhead; positivity)

theorem overhead_cost (s : ℝ) (y : Postorder.Job F) (d : ℕ) :
    y.overhead ≤ passCharge s y d :=
  (effort_min ..).trans (effort_cost ..)

theorem correct (y : Postorder.Job F) :
    masked (y.shape,y.rows,y.previous) = y.vectors := by
  funext i j
  change rectangle y.count y.width _ i j = rectangle y.count y.width _ i j
  by_cases a : i < y.count
  · have f : y.shape.mask i = (y.flags i).2.2.2.2 := tab_in (fun _ => false) (fun t => (y.flags t).2.2.2.2) a
    rw [rectangle,tab_in _ _ a,rectangle,tab_in _ _ a]
    exact congrFun (congrArg (fun g : ℕ → Bool => tab 0 y.width (fun j => if g j then y.table i j else 0)) f) j
  · simp [rectangle,tab,a]

theorem paid_vectors (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Postorder.Job F) (d : ι → ℕ)
    (g : ∀ i, Grounded (z i) (d i)) (p : ∀ i, 0 < (z i).count) :
    Paid F z (fun i => (z i).vectors) (fun i => passCharge s (z i) (d i)) := by
  have y := Paid.input (F:=F) (a:=z) (T:=fun i => passCharge s (z i) (d i))
  have u := (Job.paid_shape z).mono (fun i => overhead_cost s (z i) (d i))
  have v := (paid_previous z d g p).mono (fun i => effort_cost s (z i) (d i))
  let q : ι → Grove.Request F := fun i => ((z i).shape,(z i).rows,(z i).previous)
  have l := paid_masked P hs q (H:=d) (fun i => ready (g i).sound (g i).low)
  exact (u.pair (y.snd.snd.snd.pair v)).seq ((l.congr (fun i => correct (z i))).mono
    (fun i => le_add_of_nonneg_left (zero_le_one.trans
      ((Job.enough z i).trans (effort_min ..)))))


end NR15.Canvas
