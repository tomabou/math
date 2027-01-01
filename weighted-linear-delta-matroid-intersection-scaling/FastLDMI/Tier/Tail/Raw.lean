import FastLDMI.Tier.Tail.Basis

/-! # Measured entry and exit for the sparse request -/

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


def openAt (cfg : Solver T I K) (α : I → ℤ) (want : Bool) (H : ℕ) (u : Memory T I K) := do
  let U ← ref u.active
  let p ← ref u.price
  let m ← ref u.marks
  let f ← ref u.snap
  let w ← Flux.weights cfg.right α m
  let a ← Tier.Request.run cfg.left cfg.right cfg.both cfg.pos cfg.fast (toDepth cfg.threshold H) H
    cfg.pick want U p w f
  install cfg.left u a

def query (cfg : Solver T I K) (α : I → ℤ) (want : Bool) (H : ℕ) (y : Face T I K)
    (f : Install.Snapshot T I K) :=
  Tier.Request.run cfg.left cfg.right cfg.both cfg.pos cfg.fast (toDepth cfg.threshold H) H
    cfg.pick want y.chart.live y.chart.price (weight α y.marks) f

theorem open_val (cfg : Solver T I K) (α : I → ℤ) (want : Bool) (H : ℕ) (y : Face T I K)
    (f : Install.Snapshot T I K) :
    (openAt cfg α want H (display y f)).val =
      next (display y f) (query cfg α want H y f).val.1 (query cfg α want H y f).val.2 := by
  have h := install_val cfg.left (display y f) (query cfg α want H y f).val
  unfold openAt
  rw [bind_val,bind_val,bind_val,bind_val,bind_val,bind_val]
  simp only [ref_val,display,weights_val]
  exact h

theorem open_time (cfg : Solver T I K) (α : I → ℤ) (want : Bool) (H : ℕ) (y : Face T I K)
    (f : Install.Snapshot T I K) :
    (openAt cfg α want H (display y f)).time ≤
      64*(cfg.left.len+cfg.right.len+1) + (query cfg α want H y f).time := by
  have t := Flux.weights_time cfg.right α y.marks
  have h := install_time cfg.left (display y f) (query cfg α want H y f).val
  have add {x y n a b : ℕ} (z : x ≤ 4+b*25) (f : y ≤ 32*(a+1)) :
      2+(2+(2+(2+(x+1+(n+1+y)))) ) ≤ 64*(a+b+1)+n := by omega
  unfold openAt
  rw [bind_time,bind_time,bind_time,bind_time,bind_time,bind_time]
  simp only [ref_val,ref_time,display,weights_val]
  exact add t h


end
end FastLDMI.Tier.Tail
