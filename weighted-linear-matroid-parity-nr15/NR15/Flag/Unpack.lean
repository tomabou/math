import NR15.Flag.Slide
import NR53.WideLabPackHistory
import NR53.WideLabSurveyEligible

/-! A dense pass over just the exposed archive is possible even when
the old coefficients are absent. A backwards timestamp scan and two
logarithmic probes per cell reconstruct their entire active rectangle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Unpack
open NR53 NR53.Front NR53.Wedge.Spin.Deferred.Ledger.Pack
open NR53.Phys.Reader.Collect.Balance
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Replace.Packet F} {M : Mem (Pile F)} {i k : ℕ}

abbrev Layout := ℕ × Replace.Settings
def layout (x : Replace.Packet F) : Layout := (x.1,x.2.1)

def span (g : Layout) := ((g.1:ℝ)+1)*((g.2.1:ℝ)+1)
def tape (g : Layout) : Times :=
  ((g.1,tab (0,0) (g.1+1) (fun k => (0,k))),
    tab 0 (g.1+1) (fun k => if k = 0 then 0 else (g.2.2 (k-1)).2.2.2.1),
    tab (fun _ => 0) g.1 (fun k => tab 0 g.2.1 (fun i =>
      if (g.2.2 k).2.2.2.2 i then 0 else k+1)))
def clock (g : Layout) := ages (tape g) g.2.1

theorem run (l : i < x.2.1.1) (b : k < x.1) :
    runsFor (tape (layout x)) i k =
      if (x.2.1.2 k).2.2.2.2 i then (x.2.1.2 k).2.2.2.1 else 0 := by
  simp only [runsFor,tape,layout,Postorder.Split.cut,tab_in _ _ (Nat.succ_lt_succ b),
    tab_in _ _ l,tab_in _ _ b]
  by_cases q : (x.2.1.2 k).2.2.2.2 i = true <;> simp [q,tab_in _ _ (Nat.succ_lt_succ b)]

theorem elapsed (l : i < x.2.1.1) (b : k ≤ x.1) :
    clock (layout x) i k = suffix x i k := by
  induction b using Nat.decreasingInduction with
  | self => exact (ages_zero (v₀:=tape (layout x)) l).trans (suffix_end ..).symm
  | of_succ k b ih =>
    unfold clock at *
    rw [ages_step (show i < (layout x).2.1 from l) (show k < (tape (layout x)).1.1 from b),ih,run l b,suffix_succ x i k]

def columns (g : Layout) (M : Mem (Pile F)) : Grid F :=
  let E := probeSum M g.2.1 g.1 (clock g)
  rectangle g.1 g.2.1 fun k i => if i = (g.2.2 k).1 then 1 else E k i

theorem exactCols (a : Checked x.2.1.1 x) (v : Uses x.2.1.1 x M) :
    columns (layout x) M = Replace.rows x := by
  apply rectangle_congr
  intro k i b l
  change k < x.1 at b
  change i < x.2.1.1 at l
  change (if i = (x.2.1.2 k).1 then 1 else probeSum M x.2.1.1 x.1 (clock (layout x)) k i) = x.2.2 k i
  by_cases q : i = (x.2.1.2 k).1
  · rw [ite_eq_left q]
    obtain ⟨j,w,y⟩ := a.unit b
    rw [q,w,y]
  · rw [ite_eq_right q,probeSum,rectangle_in _ b l]
    rw [elapsed l b.le,elapsed l b]
    exact by_probe a v ⟨i,l⟩ b q

def rebuild (x : Postorder.Job F) (M : Mem (Pile F)) : Postorder.Job F :=
  ((x.count,(x.width,x.flags),columns (layout x.1) M),x.2)

theorem refreshed {j : Postorder.Job F} (a : Checked j.width j.1) (v : Uses j.width j.1 M) :
    (rebuild j M).refreshed = j.refreshed := by
  have e : Replace.rows (rebuild j M).1 = Replace.rows j.1 := by
    apply rectangle_congr
    intro k i b l
    change columns (layout j.1) M k i = _
    rw [exactCols a v,Replace.rows]
    exact rectangle_in _ b l
  have p : (rebuild j M).previous = j.previous := by
    unfold Postorder.Job.previous Replace.solve
    rw [e];rfl
  have r : (rebuild j M).vectors = j.vectors := by
    unfold Postorder.Job.vectors Postorder.Job.table
    rw [p];rfl
  have t : (rebuild j M).arg = j.arg := by
    unfold Postorder.Job.arg
    rw [r];rfl
  have u : (rebuild j M).solve = j.solve := by
    unfold Postorder.Job.solve
    rw [t];rfl
  unfold Postorder.Job.refreshed Postorder.Job.newFlags Postorder.Job.newCols
  rw [u];rfl

end NR15.Flag.Unpack

