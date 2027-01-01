import FastLDMI.TS2.Virtual.Reach
import FastLDMI.Window.Cruise.Drift
import FastLDMI.Window.Span.Calm

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Virtual

open Gliding Scan Polar.Port
open Star (unitVec unit_dot dot_unit)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {E : Scan.Data V K} {R : Trace V} {i j k h : V}
    {S T : Finset V} {u f g x : V → K} {a b : K}

open Motion SpanRun Cruise
variable {P : Tier.Book V K} {Y : Tier.Bin V K} {M : Polar.Change V K}
    {y : Store V K} {z : Trace (H V)} {a₀ : V → Star.Kind} {t : Finset V} {l θ : ℤ}

theorem down (w : InForce y a₀ t l z) (p : z.on (inl i)) :
    (cruise y.m a₀ f).down y.m i :=
  down_iff.mpr ((w.live _).mp p)

variable (w : InForce y a₀ t l z) (v : Glide P Y t l θ y M a₀ f)
include w v

theorem assignee (p : z.on (inl i)) (n : f i ≠ 0) :
    z.target (inl i) = inl (y.m i) := by
  obtain ⟨k,d⟩ := v.shear n
  have h : i ∉ t := fun u => by rw [(w.flow.special u).1] at k;contradiction
  rcases w.order.cell _ p with r|r
  · exact (d (by simpa [display,problem,Motion.head,h] using r)).elim
  simpa [display,problem,Motion.head,h] using r.symm

theorem column (p : z.on (inl i)) : axis z (Gauge.extra f) (inl i) =
    Gauge.extra ((cruise y.m a₀ f).column i) := by
  rw [axis,Decision.column,v.shear.rate]
  change unitVec K (inl i) - f i • unitVec K (z.target (inl i)) =
    Gauge.extra (Scan.col i (y.m i) (f i))
  by_cases n : f i = 0
  · ext j; cases j <;> simp [n,Scan.col,Gauge.extra,unitVec,Pi.single_apply]
  rw [assignee w v p n]
  ext j; cases j <;> simp [Scan.col,Gauge.extra,unitVec,Pi.single_apply]

theorem block (e : y.m i = y.m j) :
    (cruise y.m a₀ f).column i ⬝ᵥ tight y.q y.B *ᵥ (cruise y.m a₀ f).column j = 0 := by
  let d := cruise y.m a₀ f
  rw [←Decision.form,Decision.transformed,mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases g : d.back k j = 0
  · exact mul_eq_zero_of_right _ g
  rw [mul_apply]
  apply mul_eq_zero_of_left
  apply sum_eq_zero
  intro m _
  rw [transpose_apply]
  by_cases h : d.back m i = 0
  · exact mul_eq_zero_of_left h _
  have p : y.m m = y.m k := (v.plan.shape.scoped_col h).trans
    (e.trans (v.plan.shape.scoped_col g).symm)
  have q : y.B m k = 0 := by_contra fun n => v.beginAt.cache.border _ _ trivial trivial n p
  simp [tight,lead,q]

end Virtual

end
end FastLDMI.TS2
