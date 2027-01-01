import FastLDMI.Audit.MassTier.Service
import FastLDMI.Tier.Panel.Physical

/-! # Reading mass from the memory delivered to a caller -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Mass
open Polar Arbor Tier Tier.Sectional Numeric Scaling Tier.Traverse Pulse
open Tier.Rewrite Tier.Install Numeric.Dynamic Tier.Flux Tier.Service
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3100

variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  [DecidableEq K]

open Tier.Panel

omit [Field K] [DecidableEq K] [DecidableEq I] in
theorem Conserved.applied {u : Store (Axes T I) K} {v : Finset T × Snapshot T I K}
    {x y : Memory T I K} (h : Conserved u v) (e : x = Panel.next y v.1 v.2) :
    mass x.snap.tree.q = mass u.q := by
  subst x
  exact h.eq

end
end FastLDMI.Audit.Mass
