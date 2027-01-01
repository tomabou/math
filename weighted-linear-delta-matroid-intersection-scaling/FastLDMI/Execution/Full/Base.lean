import FastLDMI.Execution.Full.Record

/-! # Keeping the ordered call tree at the same duration -/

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

namespace Operational

theorem recorded (d : P.Stable) (h : P.executes test J s r) :
    Detailed P test J s (erase r) r :=
  (detailed_iff d).mpr ⟨h,rfl⟩

theorem same_cost (d : P.Stable) (h : P.executes test J s r) :
    r.cost = (erase r).cost := (recorded d h).events.symm

theorem same_duration (d : P.Stable) (h : P.executes test J s r) :
    r.cost = r.clock := (same_cost d h).trans (recorded d h).paid

theorem trace_expand (d : P.Stable) (f : P.Rigid)
    {l : Record P test n x y} (h : run P test J s l) :
    ∃ r : P.Transcript test n x y, P.executes test J s r ∧ erase r = l := by
  obtain ⟨b,p,_⟩ := detailed d f h
  exact ⟨b,p.executes,p.erased⟩

theorem cost_preserved (d : P.Stable) (test : ZeroOracle z)
    {J : IntegerInput n x y K} (h : IsSkew J) (s : LDMI.Result n x y) (t : ℕ) :
    P.Physical test J s t ↔ ∃ r, P.executes test J s r ∧ t = r.cost := by
  rw [Program.physical_iff_executes d test h]
  constructor <;> rintro ⟨r,e,t⟩
  · exact ⟨r,e,t.trans (same_duration d e).symm⟩
  · exact ⟨r,e,t.trans (same_duration d e)⟩

end Operational

end
end FastLDMI

