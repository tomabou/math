import FastLDMI.Tier.Service.Status

/-! # A single descent, choice, pivot, bottom-up replay and installation -/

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

/-- The same dimension and frequency certificates are used on every
branch, including the empty traversal. -/
structure Scale (g : MM.Kernels) (ε S T B C : ℝ) (m N H M u s : ℕ) : Prop where
  opening : Stream.settings g.menu C ε m H s M
  installation : Reform.Conditions g ε S T B C m N H M u s

structure Admits (V : Type) [Fintype V] (policy : Policy) (H m : ℕ) : Prop where
  depth : policy.within 0
  threshold : 0 < policy.threshold
  width : m ≤ policy.threshold^2
  bound : Stream.Reach V policy H

variable [DecidableEq K]

def pivot (a : Axis T) (b : Axis I) (r : Axis (Axes T I)) (pos : 0 < r.len)
    (g : MM.Kernels) (mode : Adapt.Mode) (H : ℕ) (c : Record I) (p : T → ℤ) (w : I → ℤ)
    (x : Traverse.State (Axes T I) K) (j : Stream.Report (Axes T I) K r.len)
    (u : Finset T × Finset (Fin r.len)) : Pulse (Finset T × Snapshot T I K) := do
  let t ← fst u
  let J ← snd u
  let e ← ref j.axis
  let F ← ref j.events
  let X ← ref j.matrix
  let f ← Install.run r a b g pos mode H c t p w x e F X J
  Pulse.join t f

def continueAt (a : Axis T) (b : Axis I) (r : Axis (Axes T I)) (pos : 0 < r.len)
    (g : MM.Kernels) (mode : Adapt.Mode) (H : ℕ) (pick : Picker T I K)
    (want : Bool) (U : Finset T) (p : T → ℤ) (w : I → ℤ) (y₀ : Snapshot T I K)
    (u : Traverse.State (Axes T I) K × Stream.Report (Axes T I) K r.len) := do
  let x ← fst u
  let j ← snd u
  let d ← pick a b r want U y₀ x j
  let c ← ref y₀.saved
  pivot a b r pos g mode H c p w x j d

def run (a : Axis T) (b : Axis I) (r : Axis (Axes T I)) (pos : 0 < r.len)
    (g : MM.Kernels) (mode : Adapt.Mode) (H : ℕ) (pick : Picker T I K)
    (policy : Policy) (want : Bool) (U : Finset T) (p : T → ℤ) (w : I → ℤ)
    (y₀ : Snapshot T I K) := do
  let d ← ref g.menu
  let t ← ref y₀.tree
  let z ← ref y₀.bank
  let u ← Stream.expand r d H policy t z
  continueAt a b r pos g mode H pick want U p w y₀ u

def amount (B C ε : ℝ) (tax : Tariff) (N m k H M u s a b j d : ℕ) (mode : Adapt.Mode) :=
  Stream.openingPrice C ε m k s M a b + tax j a b + 64 +
    Install.costBound B C ε N m m k H M u s (j+d) mode

structure Charge (policy : Policy) (m a b l r k j d diff : ℕ) : Prop where
  steps : k ≤ m
  support : j ≤ m
  pick : j ≤ 2 + 2*diff + 2*policy.threshold
  edges : d ≤ 2*(a-l)
  col : l ≤ a
  area : r ≤ b


end
end FastLDMI.Tier.Service
