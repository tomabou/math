import FastLDMI.Tier.Tiny.Surcharge

/-! # The complete original support pays for every newly observed pair -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service Panel Tail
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



theorem fees (v : Eligible cfg h α o₀ y f C)
    (b : Rewrite.Witness P f.saved y.chart.live y.chart.price (weight α y.marks)) :
    Tiny.Raise P (newer P C) (axes ∅ (o₀ ∆ f.saved.saved)) (axes ∅ C) := by
  refine ⟨rfl,?_,?_,?_,axes_subset.mpr ⟨Subset.refl _,v.switches⟩,fun _ => rfl⟩
  · rw [b.mate]; rintro (i|i|i) <;> rfl
  · rw [b.mate]; rintro (i|i|i) <;> simp [FastLDMI.mate]
  rw [b.mate]; rintro (i|i|i) <;> simp [FastLDMI.mate]

theorem markers (v : Eligible cfg h α o₀ y f C)
    (b : Rewrite.Witness P f.saved y.chart.live y.chart.price (weight α y.marks)) :
    Trail.History cfg.threshold (axes ∅ (o₀ ∆ f.saved.saved)) P.mate P.pay
      f.bank (beginFrom f.tree f.bank) := by
  rw [b.mate,b.pay]
  exact v.tag

theorem support (T : Type) (o l : Finset I) :
    (axes (∅:Finset T) (o ∆ l)).card = 2*flips o l := by
  rw [axes_card,flips_eq,card_empty]
  omega

end
end FastLDMI.Tier.Tiny
