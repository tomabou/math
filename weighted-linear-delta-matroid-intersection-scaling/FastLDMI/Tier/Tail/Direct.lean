import FastLDMI.Tier.Tail.Update

/-! # Immediate observation touches only genuinely exchanged pairs -/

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

def directMask (y : Face T I K) (f g : Snapshot T I K) :=
  candidate y.marks f.saved.saved g.saved.saved

theorem direct_sub : directMask y f g ⊆ f.saved.saved ∆ g.saved.saved :=
  Flux.scope (want:=true) (base:=y.marks)

structure Direct (cfg : Solver T I K) (A : Mat (Axes T I) K) (α : I → ℤ)
    (y : Face T I K) (f : Snapshot T I K) (y' : Face T I K) (u : Memory T I K) : Prop where
  state : u = display y' u.snap
  actual : Actual A α y' u.snap
  same : y'.marks = y.marks
  valid : Eligible cfg 0 α f.saved.saved y' u.snap (directMask y f u.snap)
  clear : Clear u.snap.bank All u.snap.tree 0
  move : y.Consume true (y'.watch (directMask y f u.snap))

theorem Opened.direct (p : Opened cfg γ N₀ A α y f true 0 u₁ cost)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y) :
    ∃ y', Direct cfg A α y f y' u₁ := by
  obtain ⟨t,j,u,two,_,r⟩ := p.semantics
  obtain ⟨y',m,b⟩ := Panel.pivot v a r u
  have g : directMask y f u₁.snap ⊆ u₁.snap.saved.visible := direct_sub.trans r.observed
  refine ⟨y',⟨j.trans (m.shown _ _),b,m.marks,⟨⟨g,?_,?_⟩,direct_sub,?_⟩,Tail.clear 0 r,?_⟩⟩
  · intro i h
    rw [m.marks]
    exact (mem_filter.mp h).2.2
  · exact fun i h => r.reading.proof i (g h)
  · rw [m.marks]
    exact p.carry.changes.first r.observed
  obtain ⟨d,R,h,rfl⟩ := m
  refine Or.inr ⟨_,_,_,_,h,two rfl,?_,fun q => by contradiction,rfl⟩
  intro i n
  have l := g n
  have e := a.projects.fixed i (r.direct rfl l)
  have z := b.projects.fixed i l
  have k := direct_sub n
  change i ∈ y.origin ∆ d ↔ i ∈ u₁.snap.saved.saved at z
  simp only [mem_symmDiff] at z k
  tauto

end
end FastLDMI.Tier.Tail
