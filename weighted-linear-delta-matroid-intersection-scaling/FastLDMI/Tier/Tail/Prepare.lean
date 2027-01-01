import FastLDMI.Tier.Tail.Frame
import FastLDMI.Tier.Tail.Credit

/-! # Deterministic margin search on the physical memory -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tail
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service Panel
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {want : Bool} {o₀ v₀ w₀ : Finset I} {base : I → Mark} {g : Snapshot T I K}

variable {a₀ : Axis T} {b₀ : Axis I} {pick : Picker T I K} {tax : Tariff}
  {l d₁ l₁ d₂ n c₁ c₂ k₀ : ℕ} {mode : Adapt.Mode} {y₀ : Snapshot T I K}

variable {A' R₀ : Mat (Axes T I) K} {β : I → ℤ}
  {γ h : ℕ} {r₀ : Record I}

variable {u₁ u₂ : Memory T I K} {cost paid : ℕ}

variable {cfg : Solver T I K} [DecidableEq K]



variable {π : Pricer T I K} {loc : Site T I K} {κ s R₁ : ℕ}
  {x₀ x₁ : Progress T I K}

variable {D₁ ρ u₃ : ℕ}

theorem prepared (g : Ready cfg N₀ u' γ) (p : Repairs cfg π γ N₀ κ R₁ loc)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y) (b : loc.accepts f.tree)
    (w : Funded cfg γ N₀ f) (l : 0<L)
    (sc : Margin.Config N₀ cfg.threshold u₃ R₁ D₁ ρ)
    (fits : Margin.stretch R₁ ρ * L ≤ cfg.threshold) :
    ∃ x c, prepare cfg π α R₁ D₁ (display y f,L) x c ∧ Prepared cfg γ N₀ loc A α y L x ∧
      c+reserve cfg γ N₀ κ x ≤ reserve cfg γ N₀ κ (display y f) +
        Margin.multiplier N₀ D₁ R₁ ρ * (3*κ) * (cfg.threshold * Dispatch.root L +
          changed y.marks x.marks) := by
  have r : 1 ≤ R₁ := (show 1 ≤ 2 by decide).trans sc.ratio
  have h : 8 ≤ Margin.stretch R₁ ρ := Nat.le_mul_of_pos_right 8 (Nat.mul_pos r sc.rpos)
  have j := specification g p a v b w l ((Nat.mul_le_mul_right L h).trans fits) r D₁
  have rate : 0 < 3*κ := by have := g.rate; have := p.enough; omega
  exact Margin.Spec.total sc j rate g.count fits

end
end FastLDMI.Tier.Tail
