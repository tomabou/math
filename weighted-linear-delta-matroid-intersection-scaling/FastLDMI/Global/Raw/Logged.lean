import FastLDMI.Global.Raw.Digits

/-! # A deterministic physical weighted subroutine emitting its basis history -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {q : Bank m i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {G : MM.Kernels}

open TS2.Recursive (PairTable Logging)
variable {p : Bank (rows i) i K} {A : First.M i K} {b : Fin i → ℤ}
    {s : Logger.Bundle i K}

theorem logging (w : Covered p v k) (a : Logger.cond p f) (N : ℕ) :
    Logging (logger p) N (horizon p.n N) (Logger.chargeFor p v k f N) := by
  refine ⟨logger_det w,?_⟩
  intro A alt z h b hb
  obtain ⟨_,⟨s,u,rfl⟩,t,n,r,q⟩ := digits w a alt z h (Logger.integer b) (Logger.bound w hb)
  obtain ⟨B,j⟩ := Logger.finish_state h u
  refine ⟨(Logger.deliver s).val,?_,t,B,s.1.2.raw.label,j.past,j.reached,j.ordinary,Logger.reverse w j⟩
  rw [← Logger.ingest_val] at r
  have tail : Action.calcOn (deliver (erase s)) (Logger.deliver s).val (Logger.deliver s).time := by
    rw [deliver_erase]
    exact Action.eval _
  refine ⟨_,Action.chain_of (Action.run (op:=Scaling.Driver.solve (report p)) (Logger.ingest p (A,b)) r)
    tail,?_⟩
  have i₁ := Logger.ingest_time p A b
  have i₂ := Logger.delivery_time s
  unfold Logger.chargeFor
  omega

theorem logging_le (w : Covered p v k) (a : Logger.cond p f)
    (e : horizon p.n N ≤ h) (m : Logger.chargeFor p v k f N ≤ n) :
    Logging (logger p) N h n := by
  refine ⟨logger_det w,?_⟩
  intro A alt z b r q
  obtain ⟨y,o,u,p⟩ := (logging w a N).run alt z b r q
  exact ⟨y,o.mono m,u.trans e,p⟩

end
end FastLDMI.Global.Raw
