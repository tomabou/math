import FastLDMI.Audit.MassTier.Price
import FastLDMI.Tier.Lower.Consume

/-! # Effect of both consume branches and the full release -/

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

variable {z : Zone}

theorem marked (s : Tail.Ready cfg N u₀ γ) (price : Prices cfg π γ N R loc)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y) (w : Funded cfg γ N f)
    (b : loc.accepts f.tree) (pos : 0 ≤ F)
    (fee : ∀ (o C : Finset I) i, |Tier.weight α (({y with origin := o}).watch C).marks i| ≤ F) :
    mass (Tail.consume cfg π α (display y f)).val.snap.tree.q ≤
      2 * mass f.tree.q + 10 * (Fintype.card I : ℤ) * F := by
  by_cases h : (cfg.ask (display y f)).val = true
  · have live : true = true → ¬y.chart.stopped := fun _ => (s.check a v).1.mp h
    have u := s.opened a v w (Nat.zero_le _) live
    obtain ⟨y',d⟩ := u.direct a v
    have k := repriced price d.actual u.funded (loc.keep u.location b) d.valid
      (by simp) (by simpa using d.clear) (watch_bound fee d.same _)
    have m := opened s a v w (Nat.zero_le _) live
    rw [← d.state,m] at k
    rewrite [(Tail.positive cfg π α _ h).1,Tail.charge_val]
    exact k
  rewrite [(Tail.negative cfg π α _ h).1]
  exact idle f pos

variable (p : Lower.Spec cfg π N u₀ γ κ R D ρ loc)
include p

theorem release (a : Actual A α y f) (_v : Numeric.Valid A' α B y)
    (h : Lower.Active cfg N γ R ρ z f) :
    mass (cfg.full α false (display y f)).val.snap.tree.q = mass f.tree.q :=
  released p.core a h.ledger

theorem unmarked (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (h : Lower.Active cfg N γ R ρ z f) (m : z.marked = false) :
    mass (Lower.consume cfg π α z.marked (display y f)).val.snap.tree.q = mass f.tree.q := by
  rewrite [m,Lower.consume,test_val,if_neg Bool.false_ne_true]
  exact single p.core a v (h.clean m)

theorem consume (price : Prices cfg π γ N R loc)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (h : Lower.Active cfg N γ R ρ z f) (b : loc.accepts f.tree)
    (pos : 0 ≤ F)
    (fee : ∀ (o C : Finset I) i, |Tier.weight α (({y with origin := o}).watch C).marks i| ≤ F) :
    mass (Lower.consume cfg π α z.marked (display y f)).val.snap.tree.q ≤
      2 * mass f.tree.q + 10 * (Fintype.card I : ℤ) * F := by
  by_cases e : z.marked = false
  · exact (unmarked p a v h e).le.trans (idle f pos)
  have t : z.marked = true := by
    cases m : z.marked with
    | false => exact (e m).elim
    | true => rfl
  rewrite [t,Lower.consume,test_val,if_pos rfl]
  exact marked p.core price a v (h.funded t) b pos fee

end
end FastLDMI.Audit.Mass
