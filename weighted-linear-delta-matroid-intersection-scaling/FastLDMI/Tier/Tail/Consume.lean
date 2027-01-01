import FastLDMI.Tier.Tail.Charge

/-! # Decision followed by a zero-depth request only on success -/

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
theorem select {A : Type} (p : Pulse Bool) (x y : Unit → Pulse A)
    (h : p.val = true) :
    let o := (do let b ← p; test b x y : Pulse A)
    o.val = (x ()).val ∧ o.time = p.time+1+(2+(x ()).time) := by
  simp only [bind_val,bind_time,h,test_val,test_time,if_true,and_self]

theorem reject {A : Type} (p : Pulse Bool) (x y : Unit → Pulse A)
    (h : p.val ≠ true) :
    let o := (do let b ← p; test b x y : Pulse A)
    o.val = (y ()).val ∧ o.time = p.time+1+(2+(y ()).time) := by
  simp only [bind_val,bind_time,h,test_val,test_time,Bool.false_eq_true,if_false,and_self]

theorem positive (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (u : Memory T I K) (z : (cfg.ask u).val = true) :
    let p := consume cfg π α u
    let b := openAt cfg α true 0 u
    let w := charge cfg π α u b.val
    p.val = w.val ∧ p.time = (cfg.ask u).time+1+(2+(b.time+1+w.time)) := by
  exact select (cfg.ask u) (fun _ => take cfg π α u) (fun _ => ref u) z

theorem negative (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (u : Memory T I K) (z : (cfg.ask u).val ≠ true) :
    let p := consume cfg π α u
    p.val = u ∧ p.time = (cfg.ask u).time+1+(2+1) := by
  exact reject (cfg.ask u) (fun _ => take cfg π α u) (fun _ => ref u) z

end
end FastLDMI.Tier.Tail
