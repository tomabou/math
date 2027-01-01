import FastLDMI.Audit.MassTier.Price
import FastLDMI.Tier.Tail.Prepare

/-! # Starting, extending and finishing the margin search -/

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

variable {x₀ x₁ : Progress T I K} {s : ℕ}

omit [DecidableEq T] [Field K] [DecidableEq K] in
theorem report_mass (b : Axis I) (o : Finset I) (u v : Memory T I K) :
    mass (Tail.report b o u v).val.1.now.snap.tree.q = mass v.snap.tree.q := rfl

theorem start_at (g : Tail.Ready cfg N u₀ γ)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y) (w : Funded cfg γ N f)
    (e : H ≤ cfg.threshold) :
    mass (startAt cfg α (display y f,H)).val.1.now.snap.tree.q = mass f.tree.q := by
  rewrite [Tail.start_val,report_mass]
  exact opened g a v w e (want:=false) (fun t => by contradiction)

theorem step_at (g : Tail.Ready cfg N u₀ γ)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (w : Tail.Good cfg γ N A α y f x₀ s) (e : H ≤ cfg.threshold) :
    mass (stepAt cfg α (x₀,H)).val.1.now.snap.tree.q = mass x₀.now.snap.tree.q := by
  obtain ⟨y',k,d,r⟩ := w.2.live a v
  have t := opened g d (k.valid v) w.2.funded e (want:=false) (fun t => by contradiction)
  rw [← r] at t
  rewrite [Tail.step_val,report_mass]
  exact t

theorem finish_at (price : Prices cfg π γ N R loc)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y) (b : loc.accepts f.tree)
    (r : Increased cfg γ N A α y f s (R*s) x₀ x₁)
    (e : R*s ≤ cfg.threshold) (i : ℕ)
    (fee : ∀ (o C : Finset I) i, |Tier.weight α (({y with origin := o}).watch C).marks i| ≤ F) :
    mass (finishAt cfg π α (x₁,s,i)).val.snap.tree.q ≤
      2 * mass x₁.now.snap.tree.q + 10 * (Fintype.card I : ℤ) * F := by
  have c := r.state.2
  obtain ⟨y',k,d,t⟩ := c.live a v
  have h := repriced price d c.funded (loc.keep c.location b) (r.review k) e c.clear
    (watch_bound fee k.marks _)
  rw [← t] at h
  rewrite [Tail.finish_val]
  exact h

end
end FastLDMI.Audit.Mass
