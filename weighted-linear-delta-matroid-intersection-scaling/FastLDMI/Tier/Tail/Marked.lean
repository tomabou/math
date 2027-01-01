import FastLDMI.Tier.Tail.Success

/-! # Total marked consumption with payment on every outcome -/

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

theorem Ready.none (g : Ready cfg N₀ u' γ) (e : 300*unit cfg γ N₀ ≤ κ)
    (t : n ≤ 6+γ*N₀^2) (r j : ℕ) :
    n+1+(2+1)+r ≤ r+6*(3*κ)*(cfg.threshold+j) := by
  have m := g.spare e t 0
  simp only [Nat.add_zero] at m
  have k := Nat.mul_le_mul (show κ ≤ 6*(3*κ) by omega)
    (Nat.le_add_right cfg.threshold j)
  omega

theorem marked (g : Ready cfg N₀ u' γ) (p : Repairs cfg π γ N₀ κ R₁ loc)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (b : loc.accepts f.tree) (w : Funded cfg γ N₀ f) :
    let q := consume cfg π α (display y f)
    Settled cfg γ N₀ κ loc A α y f q.val q.time := by
  by_cases h : (cfg.ask (display y f)).val = true
  · exact successful g p a v b w h
  have r := g.check a v
  have stop : y.chart.stopped := by by_contra t; exact h (r.1.mpr t)
  obtain ⟨x,t⟩ := negative cfg π α _ h
  dsimp only
  rw [x,t]
  exact ⟨⟨⟨y,⟨rfl,a⟩,Or.inl ⟨stop,rfl⟩⟩,w,b⟩,g.none p.enough r.2 _ _⟩

end
end FastLDMI.Tier.Tail
