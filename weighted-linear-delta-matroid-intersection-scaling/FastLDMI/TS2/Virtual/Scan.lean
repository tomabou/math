import FastLDMI.TS2.Virtual.Solid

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

variable (w : InForce y a₀ t l z) (v : Glide P Y t l θ y M a₀ f)
    (c : Calm y a₀)
include w v c

theorem cert : Bundle z (display y t) (Gauge.extra f) := by
  refine ⟨w.order,v.plan.input.base.proper,?_,?_,?_⟩
  · rintro (i|i) p
    · rw [column w v p]
      change Motion.source V K ⬝ᵥ _ = _
      simp [dotProduct,Fintype.sum_sum_type,Gauge.extra,Motion.source]
    exact (w.blank i p).elim
  · rintro (i|i) p (j|j) r
    · exact primary w v p r
    · exact (w.blank _ r).elim
    all_goals exact (w.blank _ p).elim
  rintro (i|i) p (j|j) r
  · exact secondary w v c p r
  · exact (w.blank _ r).elim
  all_goals exact (w.blank _ p).elim

omit w v c in
theorem sees (w : InForce y a₀ {h} l z) (v : Glide P Y {h} l θ y M a₀ f)
    (c : Calm y a₀) : Gauge.Sees y.m (tight y.q y.B) h (cruise y.m a₀ f) := by
  intro i e u n
  have a := (w.live i).mpr (down_iff.mp e)
  apply (cert w v c).reach (f:=Gauge.extra u) a
  rw [column w v a]
  simpa [dotProduct,Fintype.sum_sum_type,Gauge.extra] using n

end Virtual

end
end FastLDMI.TS2
