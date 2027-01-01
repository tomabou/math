import FastLDMI.Global.Logger.Program

/-! # A complete deterministic bounded weighted subroutine with its basis history -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Logger
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  TS2.Recursive
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a : ℝ} {G : MM.Kernels}


open Numeric.Entry.StorageOps

variable {x y : EntryValue i K} {z : Result i K} {s : Bundle i K} {l : List (PairTable i K)}
    {A : First.M i K} {B : ChartMat i K} {b c : Fin i → ℤ} {γ : ℕ}


def chargeFor (p : Bank (rows i) i K) (v : Vouchers) (k : Prices) (f N : ℕ) :=
  (horizon p.n N+1) * (per p v k f+1024*p.n) + 200+30*i

theorem logging (w : Covered p v k) (a : cond p f) (N : ℕ) :
    Logging (logger p) N (horizon p.n N) (chargeFor p v k f N) := by
  refine ⟨logger_det w,?_⟩
  intro A alt z h b hb
  obtain ⟨s,u,t,n,r,q⟩ := digits w a alt z h (integer b) (bound w hb)
  obtain ⟨B,j⟩ := finish_state h u
  refine ⟨(deliver s).val,?_,t,B,s.1.2.raw.label,j.past,j.reached,j.ordinary,reverse w j⟩
  rw [← ingest_val] at r
  refine ⟨_,Action.chain_of (Action.run (op:=Scaling.Driver.solve (routines p)) (ingest p (A,b)) r)
    (Action.eval (deliver s)),?_⟩
  have i₁ := ingest_time p A b
  have i₂ := delivery_time s
  unfold chargeFor
  omega

theorem logging_le (w : Covered p v k) (a : cond p f)
    (e : horizon p.n N ≤ h) (m : chargeFor p v k f N ≤ n) :
    Logging (logger p) N h n := by
  refine ⟨logger_det w,?_⟩
  intro A alt z b r q
  obtain ⟨y,o,u,p⟩ := (logging w a N).run alt z b r q
  exact ⟨y,o.mono m,u.trans e,p⟩

end
end FastLDMI.Global.Logger
