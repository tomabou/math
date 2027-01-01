import FastLDMI.Tier.Flux.Audit

/-! # Moving from the saved ledger to one legal numerical transition -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Flux
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic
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

structure Data (A : Mat (Axes T I) K) (c : Record I) (y : Face T I K)
    (α : I → ℤ) (t : Finset T) (f : Snapshot T I K) : Prop where
  certified : Certified A f.saved (y.chart.live \ t) y.chart.price (weight α y.marks) f.bank f.tree
  value : c.balance y t f.saved α
  observed : c.saved ∆ f.saved.saved ⊆ f.saved.visible

theorem Effect.data (h : Effect policy A c y.chart.live t y.chart.price (weight α y.marks) f) :
    Data A c y α t f :=
  ⟨h.certified,h.value,h.observed⟩

theorem Data.available (h : Data A c y α t f) : f.saved.Available y t A α := by
  obtain ⟨_,_,a,_⟩ := h.certified
  exact a.lift

theorem Data.then_open (h : Data A c y α ∅ f)
    (q : Effect policy A f.saved y.chart.live ∅ y.chart.price (weight α y.marks) g)
    (s : f.saved.visible ⊆ g.saved.visible) : Data A c y α ∅ g := by
  refine ⟨q.certified,?_,consolidated (h.observed.trans s) q.observed⟩
  have z := h.value
  have w := q.value
  simp only [Record.balance,sum_empty,mul_zero,add_zero] at z w ⊢
  exact w.trans z

theorem Data.opening (h : Data A c y α ∅ f) (v : Numeric.Valid A α B y)
    (g : c.Projects α y) (s : c.saved ∆ v₀ ⊆ f.saved.visible) (want : Bool) :
    ∃ y', y.Open want y' ∧ f.saved.Projects α y' ∧
      y'.marks = audit y.marks (maskOf want y.marks c.saved v₀) f.saved.saved := by
  exact Record.open_parts g v h.value h.available (scope.trans s) (by
    intro l; simp [maskOf,l])

theorem Effect.consume (h : Effect policy A c y.chart.live t y.chart.price (weight α y.marks) f)
    (v : Numeric.Valid A α B y) (g : c.Projects α y) (s : t ⊆ y.chart.live) (two : t.card = 2)
    (l : want = true → policy.limit = some 0) :
    ∃ y', y.Consume want y' ∧ f.saved.Projects α y' ∧
      y'.marks = audit y.marks (maskOf want y.marks c.saved f.saved.saved) f.saved.saved := by
  refine Record.consume g v s two h.value h.data.available (scope.trans h.observed) ?_ scope ?_
  · cases want
    · simp [maskOf]
    exact scope.trans (h.observed.trans (h.direct (l rfl)))
  intro e
  simp [maskOf,e]

theorem Effect.release (h : Effect policy A c y.chart.live ∅ y.chart.price (weight α y.marks) f)
    (v : Numeric.Valid A α B y) (g : c.Projects α y) (l : policy.limit = none) :
    ∃ y', y.Open false y' ∧ f.saved.Projects α y' ∧ y'.marks = y.marks ∧
      y'.origin = f.saved.saved ∧ f.saved.offset = 0 := by
  obtain ⟨y',u,a,d⟩ := h.data.opening v g h.observed false
  have z := Record.Fits.exposed a (h.complete l)
  have w := a.value
  rw [z] at w
  exact ⟨y',u,a,d.trans (skipped ..),z,by omega⟩


end
end FastLDMI.Tier.Flux
