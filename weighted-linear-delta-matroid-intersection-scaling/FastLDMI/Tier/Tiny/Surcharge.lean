import FastLDMI.Tier.Tiny.Patch
import FastLDMI.Tier.Tail.Update

/-! # An observation adds four to each axis of the observed pair -/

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



def newer (P : Book (Axes T I) K) (C : Finset I) : Book (Axes T I) K :=
  {P with pay := fun i => P.pay i + if i ∈ axes ∅ C then 4 else 0}

theorem surcharge (a : Actual A α y f) (v : Review cfg h y f C) (i : I) :
    LDMI.change f.saved.saved (weight α (y.watch C).marks) i =
      LDMI.change f.saved.saved (weight α y.marks) i + if i ∈ C then 4 else 0 := by
  rw [←audit_watch a v]
  by_cases j : i ∈ C
  · have u := Mark.flip_update (y.marks i) (Bits.flag f.saved.saved i) (α i)
    rw [if_pos (v.fresh i j)] at u
    simp only [weight,Scaling.marked,LDMI.change,Flux.audit,if_pos j,Chart.record,
      Mark.flipCost,Bits.flag,decide_eq_true_eq] at u ⊢
    exact u
  simp [weight,Scaling.marked,LDMI.change,Flux.audit,j]

variable {p₀ : T → ℤ}

theorem witness (a : Actual A α y f) (v : Review cfg h y f C)
    (p : Rewrite.Witness P f.saved U p₀ (weight α y.marks)) :
    Rewrite.Witness (newer P C) f.saved U p₀ (weight α (y.watch C).marks) := by
  have t : (newer P C).pay = Trail.fee T (weight α (y.watch C).marks) f.saved.saved := by
    ext i
    rcases i with i|i|i
    · simp [newer,Trail.fee,p.pay]
    · simpa [newer,Trail.fee,p.pay] using (surcharge a v i).symm
    simpa [newer,Trail.fee,p.pay] using (surcharge a v i).symm
  change Input.mk P.mate (newer P C).pay P.mat = Input.mk FastLDMI.mate
    (Trail.fee T (weight α (y.watch C).marks) f.saved.saved) P.mat
  rw [p.mate,t]

end
end FastLDMI.Tier.Tiny
