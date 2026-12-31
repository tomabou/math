import NR53.CableSeries
import NR53.CableProgram

/-! The stored price and coefficient answer a query for any original position. The answering formula uses only the two adjacent cumulative times. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin
open Matrix Finset Module Skew Replace Replace.Adaptive Replace.Streak
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
variable {σ : Session F I} {o b k r : ℕ} {i j a : I} {z : Mem F}
variable {τ : Delayed.Task F}

variable {cut len : ℕ → ℕ}

theorem Partitioned.query (p : Partitioned σ τ cut len) (w : k < τ.1.1)
    (u : r ≤ len k) (i : I) (a : I) (e : σ.address (cut k+r) = (σ.axes a).val) :
    Delayed.query (Delayed.written τ) k (σ.axes i).val
      (σ.timeAt (cut k) r) (σ.timeAt (cut k) (r+1)) =
    σ.vector (cut k+r) a i := by
  obtain ⟨a',g⟩ := p.chain _ w
  have q := p.visit w.le
  have f := q.input (p.group _ w)
  have r₀ := (g.signals r u).selected
  have eq := σ.axes.injective (Fin.ext (r₀.symm.trans e))
  subst a'
  have y := q.output (p.group _ w) g
  have s : (σ.axes i).val < τ.1.2.1 := (σ.axes i).isLt.trans_eq p.width.symm
  have d : (Delayed.written τ).2 (σ.axes i).val k =
      (σ.gap (cut k) (len k) i,Streak.merge a (σ.series (cut k) a) (len k+1) i) := by
    rw [Delayed.logged s w,f.labels.price i,y.1,unit_at,y.2 i,sub_sub_cancel]
  have v : ((Delayed.written τ).1 k).1 = (σ.axes a).val := y.1
  rw [Delayed.query,d,v]
  by_cases j : i = a
  · rw [j,ite_eq_left rfl,(g.signals r u).self_at]
  rw [ite_eq_right (show (σ.axes i).val ≠ (σ.axes a).val from
    fun h => j (σ.axes.injective (Fin.ext h))),g.read_step u _ j]
  split
  next c =>
    exact (g.recover.reads i (g.time.bounds u c).2).symm
  · rfl

end NR53.Wedge.Spin
