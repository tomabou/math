import FastLDMI.Execution.Parity.Public
import FastLDMI.Execution.Operational

/-! # The exact sign and carry fees of an installed public program

Every projected public run has a sign callback with the two charged
entry paths described by `ParityAudit.Initial`. Both decoder halvings
are exact for each fee at every sign and carry callback. Separately,
`ParityAudit.quotient` allows odd signed prices in local parity tests.
-/

open LDMI
namespace FastLDMI.ParityAudit

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

theorem run_fees {K : Type} [Field K] {z : K → Bool} {test : ZeroOracle z}
    {P : Global.Program} {n x y : ℕ} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {l : Operational.Record P test n x y}
    (h : IsSkew J) (u : Operational.run P test J s l) :
    HasFirst l.tape ∧ Covered l.tape := by
  letI := test.equality
  let v := (Operational.install P K n x y).pages
  have pos : 0 < v.multiplier := by change 0 < (64 : ℕ); decide
  have a := outer v u.2
  obtain ⟨_,_,e⟩ := Whole.order_outer v pos h u.2
  refine ⟨a.hasFirst ?_,a⟩
  rw [e]
  exact List.mem_cons_self

end FastLDMI.ParityAudit
