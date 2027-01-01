import FastLDMI.Tier.Tail.Expand

/-! # Interface for repricing only the newly observed free pairs -/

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



/-- A predicate on the root arrays, stable under changes of representatives.
For a concrete period it carries the placement inequalities. -/
structure Site (T I K : Type) [DecidableEq T] [DecidableEq I] [Field K] where
  accepts : Store (Axes T I) K → Prop
  keep : ∀ {u v}, Location u v → accepts u → accepts v

/-- A price pass at depth s sees the actual old memory, a visible mask
and the base weights. The returned snapshot is paired with the revised
marks by the caller. -/
abbrev Pricer (T I K : Type) :=
  (I → ℤ) → ℕ → Finset I → Finset I → Memory T I K → Pulse (Snapshot T I K)

variable {π : Pricer T I K} {loc : Site T I K} {κ s R₁ : ℕ}

structure Review (cfg : Solver T I K) (s : ℕ)
    (y : Face T I K) (f : Snapshot T I K) (C : Finset I) : Prop where
  visible : C ⊆ f.saved.visible
  fresh : ∀ i ∈ C, (y.marks i).fresh (Bits.flag f.saved.saved i)
  shallow : ∀ i ∈ C, Near cfg s f i

structure Eligible (cfg : Solver T I K) (s : ℕ) (α : I → ℤ) (o : Finset I)
    (y : Face T I K) (f : Snapshot T I K) (C : Finset I) : Prop
    extends Review cfg s y f C where
  switches : C ⊆ o ∆ f.saved.saved
  tag : Trail.Saved cfg.threshold (weight α y.marks) o f

def Spare (s : ℕ) (g : Snapshot T I K) :=
  ∀ L : ℕ, 0 < L → 8*L ≤ s → Clear g.bank All g.tree (2*L)

structure Restored (cfg : Solver T I K) (γ N : ℕ) (loc : Site T I K)
    (A : Mat (Axes T I) K) (α : I → ℤ) (y : Face T I K)
    (s : ℕ) (C : Finset I) (f g : Snapshot T I K) : Prop where
  same : g.saved = f.saved
  known : Known g.saved g.bank
  certified : Rewrite.Certified A g.saved y.chart.live y.chart.price
    (weight α ((y.watch C).marks)) g.bank g.tree
  funded : Funded cfg γ N g
  location : loc.accepts g.tree
  spare : Spare s g

structure Repairs (cfg : Solver T I K) (π : Pricer T I K) (γ N κ R₁ : ℕ)
    (loc : Site T I K) : Prop where
  enough : 300*unit cfg γ N ≤ κ
  priced : ∀ {A α y f s o C}, Actual A α y f → Funded cfg γ N f →
    loc.accepts f.tree → Eligible cfg s α o y f C → R₁*s ≤ cfg.threshold →
    Clear f.bank All f.tree (R₁*s : ℕ) →
    let x := π α s o C (display y f)
    Restored cfg γ N loc A α y s C f x.val ∧
      x.time+potential cfg γ N x.val ≤ potential cfg γ N f +
        κ*(cfg.threshold*Dispatch.root (R₁*s) + flips o f.saved.saved)

end
end FastLDMI.Tier.Tail
