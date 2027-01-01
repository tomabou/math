import FastLDMI.Tier.Panel.Solver

/-! # A physical decision is precisely failure of the chart stopping condition -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Panel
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

variable {A' R₀ : Mat (Axes T I) K} {β : I → ℤ}
  {γ h : ℕ} {r₀ : Record I}

variable {u₁ u₂ : Memory T I K} {cost paid : ℕ}

variable {cfg : Solver T I K} [DecidableEq K]

theorem decided (s : Correct cfg N₀ u' γ)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y) :
    (cfg.ask (display y f)).Ensures (fun z => z = true ↔ ¬ y.chart.stopped)
      (6 + γ*N₀^2) := by
  obtain ⟨P,M,j,_⟩ := a.forest
  obtain ⟨h,paid⟩ := s.trial j
  refine ⟨h.trans (Service.success j (a.exact.change v) a.projects),?_⟩
  have plus {n m : ℕ} (a : n ≤ m) : 2+(2+(2+n)) ≤ 6+m := by omega
  exact plus paid

def invocation (cfg : Solver T I K) (α : I → ℤ) (want : Bool) (y : Face T I K)
    (f : Install.Snapshot T I K) :=
  Service.run cfg.left cfg.right cfg.both cfg.pos cfg.fast .dense cfg.both.len
    cfg.pick (entire cfg.threshold) want y.chart.live y.chart.price (weight α y.marks) f

theorem full_val (cfg : Solver T I K) (α : I → ℤ) (want : Bool) (y : Face T I K)
    (f : Install.Snapshot T I K) :
    (cfg.full α want (display y f)).val =
      next (display y f) (invocation cfg α want y f).val.1 (invocation cfg α want y f).val.2 := by
  have h := install_val cfg.left (display y f) (invocation cfg α want y f).val
  unfold Solver.full
  rw [bind_val,bind_val,bind_val,bind_val,bind_val,bind_val]
  simp only [ref_val,display,weights_val]
  exact h

theorem full_time (cfg : Solver T I K) (α : I → ℤ) (want : Bool) (y : Face T I K)
    (f : Install.Snapshot T I K) :
    (cfg.full α want (display y f)).time ≤
      64*(cfg.left.len+cfg.right.len+1) + (invocation cfg α want y f).time := by
  have t := Flux.weights_time cfg.right α y.marks
  have h := install_time cfg.left (display y f) (invocation cfg α want y f).val
  have add {x y n a b : ℕ} (z : x ≤ 4+b*25) (f : y ≤ 32*(a+1)) :
      2+(2+(2+(2+(x+1+(n+1+y)))) ) ≤ 64*(a+b+1)+n := by omega
  unfold Solver.full
  rw [bind_time,bind_time,bind_time,bind_time,bind_time,bind_time]
  simp only [ref_val,ref_time,display,weights_val]
  exact add t h


end
end FastLDMI.Tier.Panel
