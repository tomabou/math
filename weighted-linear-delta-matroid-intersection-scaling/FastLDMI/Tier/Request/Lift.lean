import FastLDMI.Tier.Request.Post

/-! # Transfer predicates and budgets from installation to the pivot -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Request
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service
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



theorem lift {A₀ : Finset T → Snapshot T I K → Prop}
    (a₀ : Axis T) (b₀ : Axis I) (pos : 0 < r.len)
    (g : MM.Kernels) (policy : Policy) (H : ℕ) (c : Record I) (p : T → ℤ) (w : I → ℤ)
    (x : Traverse.State (Axes T I) K) (j : Stream.Report (Axes T I) K r.len)
    (t : Finset T) (J : Finset (Fin r.len))
    (z : (install r a₀ b₀ g pos policy H c t p w x j.axis j.events j.matrix J).Ensures
      (A₀ t) n) :
    let y := pivot a₀ b₀ r pos g policy H c p w x j (t,J)
    A₀ y.val.1 y.val.2 ∧ y.time ≤ 17+n := by
  dsimp only
  rw [pivot_val,pivot_time]
  exact ⟨z.1,Nat.add_le_add_left z.2 17⟩

end
end FastLDMI.Tier.Request
