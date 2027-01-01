import FastLDMI.Tier.Lower.Clip

/-! # Paid requests on a low observation period -/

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

structure Spec (cfg : Solver T I K) (π : Pricer T I K)
    (N u γ κ R D ρ : ℕ) (loc : Site T I K) : Prop where
  core : Tail.Ready cfg N u γ
  repair : Tail.Repairs cfg π γ N κ R loc
  margin : Margin.Config N cfg.threshold u R D ρ

/-- The physical cache is used throughout one period with the initial
zone. The sole numerical constraint on its cap is imposed at reset. -/
structure Active (cfg : Solver T I K) (N γ R ρ : ℕ) (z : Zone) (f : Snapshot T I K) :
    Prop where
  low : z.high = false
  room : ∀ L, z.cap = some L → Margin.stretch R ρ * L ≤ cfg.threshold
  funded : z.marked = true → Funded cfg γ N f
  clean : z.marked = false → Clean f

def Prepared (z : Zone) (f : Snapshot T I K) :=
  ∀ L : ℕ, z.cap = some L → Clear f.bank All f.tree (2*L)

def credit (cfg : Solver T I K) (N γ κ : ℕ) (z : Zone) (x : Memory T I K) :=
  if z.marked then Tail.reserve cfg γ N κ x else 0

def fee (N κ R D ρ : ℕ) :=
  32*κ + Margin.multiplier N D R ρ * (3*κ)

variable (p : Spec cfg π N u₀ γ κ R D ρ loc)

theorem Active.ledger (s : Active cfg N γ R ρ z f) : Ledger cfg γ N f := by
  cases v : z.marked with
  | true => exact (s.funded v).ledger
  | false => exact ⟨0,(s.clean v).credit ..⟩

theorem Active.payment (s : Active cfg N γ R ρ z f) (y : Face T I K) (κ : ℕ) :
    potential cfg γ N f ≤ credit cfg N γ κ z (display y f) := by
  cases v : z.marked with
  | true => rw [credit,if_pos v]; exact Nat.le_add_right .. 
  | false => rw [Tail.empty cfg γ N (s.clean v)]; exact Nat.zero_le _

theorem credit_start (g : Tail.Ready cfg N u₀ γ) (z : Zone) (κ : ℕ) (h : Clean x.snap) :
    credit cfg N γ κ z x ≤ 6*κ*N := by
  unfold credit Tail.reserve wallet
  rw [Tail.empty cfg γ N h,Nat.zero_add]
  split
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((debt_bound ..).trans g.count)
  exact Nat.zero_le _

include p

theorem floor : 257*Tail.unit cfg γ N ≤ κ := by have := p.repair.enough; omega

theorem first : 6*(3*κ) ≤ fee N κ R D ρ := by unfold fee; omega

theorem last : 70*Tail.unit cfg γ N ≤ fee N κ R D ρ := by
  have := floor p
  have := first p
  omega

theorem cheap : 257*Tail.unit cfg γ N ≤ fee N κ R D ρ := by
  have := floor p
  have := first p
  omega

end
end FastLDMI.Tier.Lower
