import FastLDMI.Audit.MassTier.Opening
import FastLDMI.Audit.Mass.Prices

/-! # The one repricing after zero or more openings -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Mass
open Polar Arbor Tier Tier.Sectional Numeric Scaling Tier.Traverse Pulse
open Tier.Rewrite Tier.Install Numeric.Dynamic Tier.Flux Tier.Service
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxRecDepth 1200

variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  [DecidableEq K]

open Tier.Panel Tier.Tail
variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {A A' : Mat (Axes T I) K} {f g : Snapshot T I K} {x : Memory T I K}
  {R D N L H γ u₀ κ ρ : ℕ} {cfg : Solver T I K} {want : Bool}
  {π : Pricer T I K} {loc : Site T I K} {F : ℤ}

omit [Fintype T] [Fintype I] [DecidableEq T] [Field K] [DecidableEq K] in
theorem watch_bound (fee : ∀ (o C : Finset I) i, |Tier.weight α (({y with origin := o}).watch C).marks i| ≤ F)
    (e : y'.marks = y.marks) (C : Finset I) :
    ∀ i, |Tier.weight α (y'.watch C).marks i| ≤ F := by
  have q := fee y'.origin C
  simp only [Face.watch] at q ⊢
  rw [e]
  exact q

theorem repriced {s : ℕ} {o C : Finset I} (price : Prices cfg π γ N R loc)
    (a : Actual A α y f) (w : Funded cfg γ N f) (b : loc.accepts f.tree)
    (r : Eligible cfg s α o y f C) (e : R*s ≤ cfg.threshold)
    (d : Clear f.bank All f.tree (R*s : ℕ))
    (fee : ∀ i, |Tier.weight α (y.watch C).marks i| ≤ F) :
    mass (Tail.update cfg π α s o C (display y f)).val.snap.tree.q ≤
      2 * mass f.tree.q + 10 * (Fintype.card I : ℤ) * F := by
  rewrite [Tail.update_val]
  exact price a w b r e d fee

omit [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K] in
theorem idle (f : Snapshot T I K) (pos : 0 ≤ F) :
    mass f.tree.q ≤ 2 * mass f.tree.q + 10 * (Fintype.card I : ℤ) * F := by
  have u := nonneg f.tree.q
  have l : 0 ≤ 10 * (Fintype.card I : ℤ) * F := by positivity
  omega

end
end FastLDMI.Audit.Mass
