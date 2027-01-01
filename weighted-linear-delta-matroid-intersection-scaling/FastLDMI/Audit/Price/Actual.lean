import FastLDMI.Audit.Price.Finish

/-! # Recovering the unique history on the actual raw optimizer log -/

namespace FastLDMI.Audit.Price
open LDMI Numeric Numeric.Entry Numeric.Entry.StorageOps Global
open History
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3700

variable {K : Type} [Field K] [DecidableEq K] {m i t W : ℕ}
    {p : Global.Bank m i K} {v : Global.Vouchers} {k : Global.Prices}
    {h : 0 < m} {j : Page p} {l : List (Page p)} {A : Dual.Instance i K}
    {a : Scaling.Arg (Dual.Instance i K) i}
    {y old : Dual.Result m i (Global.Slot m i K)}
open Scaling Scaling.Driver Scaling.DigitSteps
variable {u z z' : StageAt m i K} {t' : ℕ}
    (bank : Covered p v k)


variable {c : Fin i → ℤ} {f : ℕ} {answer : Fin i → Bool} {log : Log (Raw.routines h p)}
    (size : 2*i+2 ≤ m)
    (rate : Numeric.Dispatch.Rate (engine p).data.M (engine p).Q p.scale f)
    (alt : Alt A) (ok : ∃ d, Complete A d) (iso : First.isolated A)
    (hc : ∀ j, (c j).natAbs ≤ sourceBound p.n W)

include bank size rate alt ok iso hc in
theorem actual (run : Scaling.DigitSteps.execute (optimizer (Raw.routines h p))
    (A,p.n,c) answer log) :
    ∃! l, Recorded h p A l (A,p.n,c) answer (ticks log) ∧ Checked p W l ∧
      List.Forall₂ (Matches h) (keys log) l := by
  have s := bank.supply h size
  obtain ⟨u,b,r,_,_⟩ := (Raw.licensed s).optimize h rate A alt ok iso c hc
  have g := (r u b).mpr ⟨rfl,rfl⟩
  have t := (optimizer_iff _ _ _ _).mpr ⟨_,run,rfl⟩
  obtain ⟨l,⟨data,z⟩,singleLog⟩ := (native bank size rate alt ok iso hc).mp t
  obtain ⟨_,_,exec,hit⟩ := solver_pair bank data g
  obtain ⟨_,eq⟩ := single (Scaling.Driver.optimizer (Raw.routines h p))
    (Raw.fixed bank h) run exec
  rw [← eq] at hit
  exact ⟨l,⟨data,z,hit⟩,fun _ a => singleLog _ ⟨a.1,a.2.1⟩⟩

end FastLDMI.Audit.Price
