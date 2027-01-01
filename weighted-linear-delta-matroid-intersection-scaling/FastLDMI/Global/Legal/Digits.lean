import FastLDMI.Global.Legal.Entry

/-! # Scaling calls only released states at a change of digit -/

open Finset LDMI Sum
namespace FastLDMI.Numeric.Entry.StorageOps
open Code Scaling Dispatch

noncomputable section
variable {X K : Type} {m i : ℕ} [Field K]
    {C : StorageOps m i K X} {E : ChartEngine m i K X}
    {P : Dynamic.Cache (width m i) m X}
    {u α build extract query f : ℕ} {S : Seed m i K} {b : Fin i → ℤ}
    {F : Finset (Fin i) → Prop} {g : ℤ}

namespace Licensed
variable (s : C.Licensed E P u α build extract query) (h : 0 < m)
    (rate : Rate E.data.M E.Q u f)

include s rate h

theorem complete {A : Matrix m i K} {x : ChartNode m i X}
    (p : Loaded E P F A b x u α) (cmp : E.Comparator A b x) :
    ∃ v, Saved E P F b v ∧ Task.Under ((C.entries h).finish E) x v
      (Engine.digitCost E.n E.data.M f (7*α) + (query+2 + 2 + 4 + 1) + 1) := by
  obtain ⟨y,a,d,done,clipped,c⟩ :=
    p.active.solve s.dimensions p.good p.fresh p.zero p.reset rate cmp
  obtain ⟨mask,⟨k,r,l⟩,eq⟩ := s.read done clipped
  have read : Task.Under (C.entries h).read y mask (query+2) :=
    ⟨_,.run r,by simp only [Clock.fields]; omega⟩
  have runCost : Task.Under (Entries.run E) x y (Engine.digitCost E.n E.data.M f (7*α)) :=
    ⟨a.total,⟨a,d,rfl⟩,c⟩
  exact ⟨(mask,y),⟨⟨eq,A,p.family,done⟩,clipped⟩,
    runCost.seq (read.save.seq (Entries.project.done (y,mask)))⟩

theorem digits (A : Code.First.M i K) (alt : Alt A) (feas : ∃ d, Complete A d)
    (z : First.isolated A) :
    DigitLaw ((C.entries h).program E) A (Driver.reset E.n) (Saved E P (Complete A))
      (Entries.priceBound E (cost E.n build extract) (query+2) f (7*α)) := by
  constructor
  · intro b sgn
    obtain ⟨B,x,r,p,lo⟩ := s.sign h A alt z feas b sgn
    obtain ⟨v,out,c⟩ := s.complete h rate p (p.reset.initial p.good sgn lo)
    exact ⟨v,out,r.seq c⟩
  intro b c v old step
  obtain ⟨B,x,r,p,lo⟩ := s.refine h A feas b c v old step
  obtain ⟨⟨_,_,same,done⟩,_⟩ := old
  have size : i ≤ E.n := by simpa using s.dimensions.pairs
  have cmp := p.reset.refine size done (same.trans p.family.symm) step lo
  obtain ⟨w,out,k⟩ := s.complete h rate p cmp
  exact ⟨w,out,r.seq k⟩

theorem optimize (A : Code.First.M i K) (alt : Alt A) (feas : ∃ d, Complete A d)
    (z : First.isolated A) {W : ℕ} (c : Fin i → ℤ)
    (hc : ∀ j, (c j).natAbs ≤ sourceBound E.n W) :
    ∃ v k, (∀ w l, Driver.optimize ((C.entries h).program E) (A,E.n,c) w l ↔ w = v ∧ l = k) ∧
      Minimum (Complete A) c (support v) ∧
      k ≤ (horizon E.n W + 1) * (Entries.priceBound E (cost E.n build extract) (query+2)
        f (7*α) + 1024*E.n) + 2 :=
  Driver.optimize_spec (s.det.functional s.engine h).deterministic (s.digits h rate A alt feas z)
    (fun _ _ p => Entries.Stored.optimum p.1) s.dimensions.positive
    (by simpa using s.dimensions.pairs) c hc

end Licensed

end
end FastLDMI.Numeric.Entry.StorageOps
