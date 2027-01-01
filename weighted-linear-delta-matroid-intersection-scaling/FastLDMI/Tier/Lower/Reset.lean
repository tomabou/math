import FastLDMI.Tier.Lower.Budget

/-! # Opening a period with bounded reserve -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Lower
open Polar Arbor Numeric Scaling Traverse Pulse Install Numeric.Dynamic Service Panel Tail
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {A A' : Mat (Axes T I) K} {f g : Snapshot T I K} {u : Store (Axes T I) K}
  {x x' : Memory T I K} {z : Zone}
  {m n M R D N L γ u₀ κ ρ a b : ℕ}
  {cfg : Solver T I K} {π : Pricer T I K} {loc : Site T I K}


variable [DecidableEq K]
variable (p : Spec cfg π N u₀ γ κ R D ρ loc)

def startZone (cfg : Solver T I K) (N u R ρ t : ℕ) :=
  Zone.make N cfg.threshold (Margin.threshold R ρ u) t

include p

theorem reset_cost (x : Memory T I K) :
    (Panel.reset cfg.right x).time+6*κ*N ≤ fee N κ R D ρ*N := by
  have h := Panel.reset_time cfg.right x
  have a := p.core.space
  have e := p.core.rate
  have d := p.repair.enough
  have b : 16+6*κ ≤ fee N κ R D ρ := by unfold fee; omega
  have w := Nat.mul_le_mul_right N b
  rw [Nat.add_mul] at w
  omega

theorem reset (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (t : 0 < y.chart.live.card) (c : Clean f) (r : Normal cfg.threshold f.bank All f.tree)
    (e : z = startZone cfg N u₀ R ρ y.chart.live.card) (lo : z.high = false)
    (b : loc.accepts f.tree) :
    let q := Panel.reset cfg.right (display y f)
    q.val = display y.reset f ∧ Mounted A α y.reset q.val ∧
    Ordinary y.reset q.val.snap.tree ∧ loc.accepts q.val.snap.tree ∧
    Active cfg N γ R ρ z q.val.snap ∧
      q.time + credit cfg N γ κ z q.val ≤ fee N κ R D ρ * N := by
  have w : ∀ L, z.cap = some L → Margin.stretch R ρ * L ≤ cfg.threshold := by
    intro L cap
    subst z
    exact p.margin.zone t lo cap
  dsimp only
  rw [Panel.reset_val]
  refine ⟨rfl,⟨rfl,a.reset⟩,a.reset.finish c v.reset,b,
    ⟨lo,w,fun _ => Funded.clean c r,fun _ => c⟩,?_⟩
  exact (Nat.add_le_add_left (credit_start p.core z κ (x:=display y.reset f) c) _).trans
    (reset_cost p _)

end
end FastLDMI.Tier.Lower
