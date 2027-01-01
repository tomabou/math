import FastLDMI.Audit.MassHigh.Base
import FastLDMI.Audit.Mass.Install

/-! # Transfer to every public algorithm, keeping the actual installation -/

open LDMI Finset
namespace FastLDMI.Audit.Mass
open Numeric.Dynamic Scaling Numeric Global Numeric.Entry Numeric.Dispatch Global.Concrete
  Envelope Reduction.Physical

set_option synthInstance.maxSize 2700
set_option maxRecDepth 3700
set_option maxHeartbeats 500000

noncomputable section

def Present (P : Global.Program) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n x y : ℕ),
    ∃ q : Price.Core n x y K, P.pages K n x y = Price.seat n x y q ∧
      Price.Appropriate n x y q ∧ ∃ v k, Mass.Installed q v k

theorem at_settings (r : Mass.Physical) (s : Spiral.System) {K : Type}
    [Field K] [DecidableEq K] (i : ℕ) {a : Margin.Settings}
    (c : Margin.Chosen (size i) s.degree 300 a) (k : Global.Prices) :
    let h := Global.shape i c
    let e := s.program.equipment K (rows i) i (size i) a.2.1 _ h
    let q := s.plan.q.driver h s.degree e
    let v := s.plan.q.vouchers (Spiral.fees s.bounds s.threshold) (size i) a.1
    Global.Covered q v k → Mass.Installed q v k := by
  let h := Global.shape i c
  let e := s.program.equipment K (rows i) i (size i) a.2.1 _ h
  have w := active_motion (K:=K) s h
  exact r s.plan.q h (e:=e) (f:=Spiral.fees s.bounds s.threshold) (D:=s.degree) (k:=k)
    w.1 w.2 (high_kit (K:=K) s h)

theorem in_system (r : Mass.Physical) (s : Spiral.System) : Present s.program := by
  intro K _ _ n x y
  obtain ⟨eq,ok,k,cov⟩ := original_page s K n x y
  have p := at_settings (K:=K) r s (labels n x y) (prepareDims_chosen s.positive n x y) k cov
  exact ⟨_,eq,ok,_,_,p⟩

theorem from_hardware (r : Mass.Physical) (x : Hardware) (v : x.Valid) :
    Present (x.program v) := by
  obtain ⟨s,rfl⟩ := v
  rw [program_eq]
  unfold Present
  rw [pages_eq]
  exact in_system r s

/-- All four price invariants are for the literal engine compiled at
the given public dimensions. No new solver or voucher is selected by
the execution. -/
theorem compiled_installed (r : Mass.Physical) (a : IntegerAlgorithm)
    (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    ∃ q : Price.Core n x y K, (compiled a).pages K n x y = Price.seat n x y q ∧
      Price.Appropriate n x y q ∧ ∃ v k, Mass.Installed q v k :=
  from_hardware r _ a.property K n x y

end
end FastLDMI.Audit.Mass
