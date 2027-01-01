import FastLDMI.Audit.CallTree.Intake

/-! # Soundness, completeness and the recursive basis-history guarantee -/

namespace FastLDMI.CallTree.Recursive
open Numeric Numeric.Entry Global Scaling.DigitSteps
noncomputable section
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3200

variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p : Bank (rows i) i K} {v : Global.Vouchers} {k : Global.Prices}


theorem logger_iff (w : Covered p v k) (j : Datum i K) (y : TS2.Recursive.Log i K) (t : ℕ) :
    Raw.logger p j y t ↔ ∃ a : Trace p, steps p j a ∧ a.answer = y ∧ a.time = t := by
  constructor
  · rintro ⟨s,m,u,⟨n,b,rfl⟩,⟨rfl,rfl⟩,rfl⟩
    obtain ⟨l,r,rfl⟩ := (solve_iff p j s n).mp b
    obtain ⟨e,h,q⟩ := Sequence.expand (chainLog p j s l)
    exact ⟨⟨s,l,e⟩,⟨r,h⟩,rfl,q.trans (chain_time p j s l)⟩
  · rintro ⟨⟨s,l,e⟩,⟨u,h⟩,rfl,rfl⟩
    obtain ⟨d,v,pay⟩ := Sequence.expand (chainLog p j s l)
    have eq : e = d := Sequence.unique (chain_safe w j s l) h v
    subst d
    have z := (solve_iff p j s _).mpr ⟨l,u,rfl⟩
    refine ⟨s,_,_,⟨_,z,rfl⟩,⟨rfl,rfl⟩,?_⟩
    exact pay.trans (chain_time p j s l)

open LDMI Numeric.Entry.Code

/-- This applies to the actual interface used in a weighted recursive
search. The result includes the saved gauge list, and the same price
bound now applies to the sum of action pieces. -/
theorem logged {N f : ℕ} (w : Covered p v k) (a : Logger.cond p f)
    {A : First.M i K} (alt : Alt A) (z : First.isolated A)
    (r : Logger.Unique A) (b : Fin i → ℕ) (h : ∀ j, b j ≤ N) :
    ∃! l : Trace p, steps p (A,b) l ∧
      l.time ≤ Logger.chargeFor p v k f N ∧
      TS2.Recursive.Logged A b (Scaling.horizon p.n N) l.answer := by
  obtain ⟨y,⟨t,u,e⟩,q⟩ := (Raw.logging w a N).run alt z r b h
  obtain ⟨l,g,rfl,rfl⟩ := (logger_iff w _ _ _).mp u
  exact ⟨l,⟨g,e,q⟩,fun _ j => unique w j.1 g⟩

end
end FastLDMI.CallTree.Recursive
