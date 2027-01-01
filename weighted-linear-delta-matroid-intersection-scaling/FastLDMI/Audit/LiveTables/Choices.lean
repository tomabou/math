import FastLDMI.Audit.LiveTables.Grid
import FastLDMI.Audit.LiveTables.Core
import FastLDMI.Audit.RootCounters.Grid
import FastLDMI.Execution.Control.Choose

/-! Use the recorded scalar comparisons to index the actual table passed to the matrix stack. -/

namespace FastLDMI.Audit.LiveTables
open MM MM.Schur
open Steps.Arithmetic
open RootCounters (enter locate)
open Coefficients (fee)
noncomputable section

variable {g : Kernels} {d : Bank} {ε B C : ℝ}
  {K : Type} [Field K] {N m n k b w f : ℕ}

def recordedBank (d : Bank) (N : ℕ) (X : Rect K m k) (Y : Rect K k n) :=
  let i := chooseRun d.steps N k
  let r := LiveMM.multiply (d.seeds i.value) N X Y
  Result.mk r.value (i.record.length + 1 + 1 + 1 + r.cost)

theorem recordedBank_exact (d : Bank) (N : ℕ) (X : Rect K m k) (Y : Rect K k n) :
    recordedBank d N X Y = LiveMM.bank d N X Y := by
  have a := choose_agrees d.steps N k
  simp only [recordedBank,LiveMM.bank,a.1,a.2]

theorem Core.selected (h : Core g ε B C) (p : 0 < N) (u : m ≤ N) (v : n ≤ N)
    (l : k ≤ N) (X : Rect K m k) (Y : Rect K k n) :
    let d := g.menu
    let i := chooseRun d.steps N k
    let r := recordedBank d N X Y
    Within (2*d.steps + N^(2*d.steps)) i.record ∧
    Matrix.of r.value = X * Y ∧ i.record.length + 3 + fee (d.seeds i.value).tables < r.cost ∧
    (r.cost : ℝ) ≤ C * Bank.roof N k ε := by
  obtain ⟨_,a,b,c⟩ := h.product K p u v l X Y
  refine ⟨choose_within p l g.menu.pos,?_⟩
  dsimp only
  rw [recordedBank_exact,(choose_agrees ..).1,(choose_agrees ..).2]
  exact ⟨a,b,c⟩

def recordedGrid (d : Bank) (N : ℕ) (X : Rect K n b) (Y : Sq K b) :=
  let i := locate d.steps N b
  let r := LiveMM.multiply (d.seeds i.value) N X Y
  Result.mk (Matrix.of r.value) (10 + (enter i).record.length + r.cost)

theorem recordedGrid_exact (d : Bank) (N : ℕ) (X : Rect K n b) (Y : Sq K b) :
    recordedGrid d N X Y = grid d N X Y := by
  simp only [recordedGrid,grid,← RootCounters.locate_eq,RootCounters.post,Pulse.invoke_time,
    Pulse.invoke_val,enter,List.length_cons]
  congr 1
  omega

theorem Grid.selected (h : Grid d N f) (u : n ≤ N) (e : Platter.Grid.Eligible N b w)
    (X : Rect K n b) (Y : Sq K b) :
    let i := locate d.steps N b
    let r := recordedGrid d N X Y
    Within (d.steps + N^d.steps) (enter i).record ∧
    r.value = X * Y ∧ 10 + (enter i).record.length + fee (d.seeds i.value).tables < r.cost ∧
    r.cost ≤ f*N*b*w := by
  obtain ⟨_,_,a,_,c⟩ := h K u e X Y
  refine ⟨RootCounters.locate_safe d.pos e.pos e.fits,?_⟩
  dsimp only
  rw [recordedGrid_exact]
  refine ⟨a,?_,c⟩
  rw [← recordedGrid_exact]
  simp only [recordedGrid,LiveMM.multiply_exact]
  exact Nat.add_lt_add_left (MatrixLoops.seed_paid _ _ _ _) _

end
end FastLDMI.Audit.LiveTables
