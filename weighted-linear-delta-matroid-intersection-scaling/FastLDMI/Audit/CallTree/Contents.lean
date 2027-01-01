import FastLDMI.Audit.CallTree.Handler
import FastLDMI.Audit.CallTree.Native
import FastLDMI.Audit.CallTree.Stable

/-! # The concrete handlers installed on raw pages -/

namespace FastLDMI.CallTree
open Envelope Reduction Reduction.Physical Numeric Numeric.Entry Global
noncomputable section
set_option maxHeartbeats 40000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

variable {K : Type} [Field K] [DecidableEq K] {m i n x y : ℕ}
  {p : Bank m i K} {h : 0 < m}

def StableBank (p : Bank m i K) :=
  ∀ b r q, (commandPlan p b r q).Stable

theorem covered_bank {v : Global.Vouchers} {k : Global.Prices}
    (r : Covered p v k) : StableBank p := command_stable r

theorem StableBank.machine (a : StableBank p) (b r q) :
    (machinePlan p b r q).Stable :=
  ⟨trivial,fun z => a b z q⟩

/-- The three storage operations and the numeric command are dispatched
on their actual arguments. Only the forest accesses a further task. -/
def installed (h : 0 < m) (p : Bank m i K) : Handler (Raw.storage h p) (Raw.machine p) where
  mount z := .calc (boot (Tier.Emit.ordinal m) p.cfg (Global.terminal h i) z)
  forest x := .invoke (Harvest.Code.task p.cfg.both p.cfg.right m) (fetchStore x)
  read x := .calc (fetchBits p x)
  command x q := machinePlan p x.tree x.raw q

theorem installed_safe (a : StableBank p) (h : 0 < m) : (installed h p).Safe where
  mount _ := trivial
  forest _ := Harvest.Code.deterministic p.cfg.both p.cfg.right m
  read _ := trivial
  command x q := a.machine x.tree x.raw q

end
end FastLDMI.CallTree
