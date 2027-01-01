import FastLDMI.Tier.Service.Program

/-! # Exact decomposition of the interpreter overhead -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Service
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux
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

variable [DecidableEq K]
  {J₀ : Finset (Fin r.len)} {z₀ : Route.Locus policy j.events}

theorem pivot_val (a : Axis T) (b : Axis I) (r : Axis (Axes T I)) (pos : 0 < r.len)
    (g : MM.Kernels) (mode : Adapt.Mode) (H : ℕ) (c : Record I) (p : T → ℤ) (w : I → ℤ)
    (x : Traverse.State (Axes T I) K) (j : Stream.Report (Axes T I) K r.len)
    (t : Finset T) (J : Finset (Fin r.len)) :
    (pivot a b r pos g mode H c p w x j (t,J)).val =
      (t,(Install.run r a b g pos mode H c t p w x j.axis j.events j.matrix J).val) := rfl

theorem pivot_time (a : Axis T) (b : Axis I) (r : Axis (Axes T I)) (pos : 0 < r.len)
    (g : MM.Kernels) (mode : Adapt.Mode) (H : ℕ) (c : Record I) (p : T → ℤ) (w : I → ℤ)
    (x : Traverse.State (Axes T I) K) (j : Stream.Report (Axes T I) K r.len)
    (t : Finset T) (J : Finset (Fin r.len)) :
    (pivot a b r pos g mode H c p w x j (t,J)).time =
      17 + (Install.run r a b g pos mode H c t p w x j.axis j.events j.matrix J).time := by
  have k (n : ℕ) :
      1 + 1 + 1 + (1 + 1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (n + 1 + (1+1+2)))))) =
        17 + n := by omega
  exact k (Install.run r a b g pos mode H c t p w x j.axis j.events j.matrix J).time


end
end FastLDMI.Tier.Service
