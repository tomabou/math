import FastLDMI.Audit.Price.Arguments
import FastLDMI.Audit.Price.Pair

/-! # Matching all subsequent digits of the very same loop -/

namespace FastLDMI.Audit.Price
open LDMI Numeric Numeric.Entry Global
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
include bank

theorem loop_pair (r : HistoryLoop h p A u z t l) (d : digitLoop (locked h p) u z' t') :
    ∃ log, During (refiningCode _ _ _) (Scaling.DigitSteps.execute (advanceScript (Raw.routines h p)))
      (lowerStage Labeled.raw u) (lowerStage Labeled.raw z') log ∧
      List.Forall₂ (Matches h) (keys log) l := by
  induction r generalizing z' t' with
  | stop u done =>
    cases d with
    | stop =>
      refine ⟨_,.stop _ ?_,?_⟩
      · rw [(eval_spec _ _).1]
        exact done
      rw [keys_guard]
      exact .nil
    | step go => simp [done] at go
  | step go hit _ ih =>
    cases d with
    | stop _ done => simp [done] at go
    | step _ run tail =>
      obtain ⟨rfl,cut⟩ := advance_pair bank hit run
      obtain ⟨_,a,_⟩ := (script_iff (advanceScript (Raw.routines h p)) _ _ _).mp
        (lowerAdvance (Raw.mounts h p) run)
      obtain ⟨_,b,s⟩ := ih tail
      refine ⟨_,.step ?_ a b,?_⟩
      · rw [(eval_spec _ _).1]
        exact go
      rw [keys_append,keys_append,keys_guard,keys_step a,List.nil_append]
      exact .cons cut s

end FastLDMI.Audit.Price
