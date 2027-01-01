import FastLDMI.Audit.Mass.Basic
import FastLDMI.Tier.Tail.Update

/-! # Observable effect required at the single repricing in a lower callback -/

open Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar Arbor Tier Tier.Panel Tier.Tail Tier.Install
noncomputable section
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3100

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K]

def Prices (cfg : Solver T I K) (π : Pricer T I K) (γ N R : ℕ) (loc : Site T I K) : Prop :=
  ∀ {A α y f s o C} {F : ℤ}, Actual A α y f → Funded cfg γ N f →
    loc.accepts f.tree → Eligible cfg s α o y f C → R*s ≤ cfg.threshold →
    Clear f.bank All f.tree (R*s : ℕ) →
    (∀ i, |weight α ((y.watch C).marks) i| ≤ F) →
    mass (π α s o C (display y f)).val.tree.q ≤
      2 * mass f.tree.q + 10 * (Fintype.card I : ℤ) * F

end
end FastLDMI.Audit.Mass
