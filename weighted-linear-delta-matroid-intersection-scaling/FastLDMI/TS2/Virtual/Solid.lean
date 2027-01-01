import FastLDMI.TS2.Virtual.Column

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

include w

theorem rising (p : z.on (inl j)) (e : z.target (inl j) = inl k) :
    velocity y.m a₀ k = 1 := by
  have n : j ∉ t := by
    intro r
    have h := w.order.cell _ p
    simp [display,problem,Motion.head,e,r] at h
  obtain ⟨k',g,_,_,d⟩ := w.bare p n
  rw [←inl.inj (g.symm.trans e)]
  exact d

include v

theorem primary (p : z.on (inl i)) (r : z.on (inl j)) :
    ((display y t).B *ᵥ axis z (Gauge.extra f) (inl i)) ⬝ᵥ axis z (Gauge.extra f) (inl j) = 0 := by
  rw [column w v p,column w v r]
  change (Motion.extend (tight y.q y.B) *ᵥ _) ⬝ᵥ _ = _
  rw [extend_mv]
  simp only [dotProduct,Fintype.sum_sum_type,elim_inl,elim_inr,Gauge.extra,Pi.zero_apply,
    mul_zero,sum_const_zero,add_zero,pos]
  change (tight y.q y.B *ᵥ (cruise y.m a₀ f).column i) ⬝ᵥ (cruise y.m a₀ f).column j = 0
  rw [dotProduct_comm]
  by_cases h : y.m j = y.m i
  · exact block w v h
  exact v.plan.clear h (.inl (down w r)) (down w p)

theorem secondary (c : Calm y a₀) (p : z.on (inl i)) (r : z.on (inl j)) :
    ((display y t).B *ᵥ axis z (Gauge.extra f) (inl i)) (z.target (inl j)) =
      Trace.row (display y t) (z.target (inl j)) (some (inl i)) := by
  have q : Alt (display y t).B := v.plan.input.base.proper.alt
  rw [column w v p,Trace.row,←q.skew]
  change (Motion.extend (tight y.q y.B) *ᵥ _) _ = Motion.extend (tight y.q y.B) _ _
  rw [extend_mv]
  cases e : z.target (inl j) with
  | inr k => rfl
  | inl k =>
    change tight y.q y.B k ⬝ᵥ (cruise y.m a₀ f).column i = tight y.q y.B k i
    rw [Decision.column,v.shear.rate,Scan.col,dotProduct_sub,dotProduct_smul,
      dot_unit,dot_unit,smul_eq_mul]
    by_cases h : f i = 0
    · rw [h,zero_mul,sub_zero]
    have e₀ : velocity y.m a₀ (y.m i) = 1 := by
      simp [velocity,w.flow.same (w.flow.fixed i),(v.shear h).1,w.flow.fixed]
    have d := rising w r e
    change _ - _ * tight y.q y.B k (y.m i) = _
    rw [c _ _ (by omega) e₀,mul_zero,sub_zero]

end Virtual

end
end FastLDMI.TS2
