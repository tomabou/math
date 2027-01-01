import FastLDMI.Execution.Full.Bill

/-! # Transporting termination, correctness and the bound with no change to the time -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 290000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s u : LDMI.Result n x y}
    {r q : P.Transcript test n x y}

theorem Operational.transfer (d : P.Stable) (f : P.Rigid) (c : ServiceTime.Certified P)
    (a : Boundary.Productive P)
    (h : IsSkew J)
    (endRun : ∃! o : LDMI.Result n x y × Record P test n x y, run P test J o.1 o.2)
    (limit : ℝ)
    (bound : ∀ s l, run P test J s l → IntegerSpec J s ∧ Safe J l ∧ (l.cost : ℝ) ≤ limit) :
    (∃! o : LDMI.Result n x y × P.Transcript test n x y, P.executes test J o.1 o.2) ∧
    (∀ s t, P.Physical test J s t ↔ ∃ r, P.executes test J s r ∧ t = r.cost) ∧
    ∀ s r, P.executes test J s r → IntegerSpec J s ∧ r.Accounted J ∧ (r.cost : ℝ) ≤ limit := by
  obtain ⟨⟨s,l⟩,e,_⟩ := endRun
  obtain ⟨r,w,_⟩ := trace_expand d f e
  refine ⟨⟨(s,r),w,?_⟩,cost_preserved d test h,?_⟩
  · rintro ⟨u,q⟩ z
    obtain ⟨v,k⟩ := Program.executes_single d f z w
    exact Prod.ext v k
  · intro u q z
    obtain ⟨v,t,b⟩ := bound _ _ (recorded d z).base
    exact ⟨v,accounted d c a h z t,by rw [same_cost d z];exact b⟩

end
end FastLDMI
