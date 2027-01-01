import FastLDMI.Audit.MassTier.Frame
import FastLDMI.Audit.MassTier.Consume
import FastLDMI.Audit.MassTier.Maximum
import FastLDMI.Tier.Lower.Prepare

/-! # Lower margin preparation has precisely one repricing phase -/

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

variable {z : Zone} {cost : ℕ}

theorem prepare (p : Lower.Spec cfg π N u₀ γ κ R D ρ loc)
    (price : Prices cfg π γ N R loc)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (h : Lower.Active cfg N γ R ρ z f) (b : loc.accepts f.tree)
    (l : z.cap = some L) (d : 0 < L)
    (fee : ∀ (o C : Finset I) i, |Tier.weight α (({y with origin := o}).watch C).marks i| ≤ F)
    (run : Tail.prepare cfg π α R D (display y f,L) x cost) :
    mass x.snap.tree.q ≤ 2 * mass f.tree.q + 10 * (Fintype.card I : ℤ) * F := by
  have m : z.marked = true := by simp [Zone.marked,l]
  have r : 1 ≤ R := (show 1 ≤ 2 by decide).trans p.margin.ratio
  have u : 8 ≤ Margin.stretch R ρ :=
    Nat.le_mul_of_pos_right 8 (Nat.mul_pos r p.margin.rpos)
  have fits := h.room L l
  have j := tracks p.core p.repair price a v b (h.funded m) d
    ((Nat.mul_le_mul_right L u).trans fits) r D fee
  have rate : 0 < 3*κ := by have := p.core.rate; have := p.repair.enough; omega
  obtain ⟨x',t,run',q,_⟩ := Margin.Spec.total p.margin j rate p.core.count fits
  rewrite [(Tail.unique cfg π α R D run run').1]
  exact q

end
end FastLDMI.Audit.Mass
