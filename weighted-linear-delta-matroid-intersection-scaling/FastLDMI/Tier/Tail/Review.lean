import FastLDMI.Tier.Tail.Update

/-! # Marking a shallower prefix at the deeper committed snapshot -/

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

def chosen (x : Progress T I K) := candidate x.now.marks x.first x.previous

theorem Increased.chosen_eq (r : Increased cfg γ N₀ A α y f s H x₀ x₁) :
    chosen x₁ = candidate y.marks f.saved.saved x₀.bits := by
  have k : x₁.now.marks = y.marks := congrArg Memory.marks r.state.2.shape
  rw [chosen,k,r.before,r.state.1]

theorem Increased.stable_subset (r : Increased cfg γ N₀ A α y f s H x₀ x₁) :
    chosen x₁ ⊆ candidate y.marks f.saved.saved x₁.bits := by
  rw [r.chosen_eq]
  exact r.stable.include_candidates _

theorem Increased.review (r : Increased cfg γ N₀ A α y f s H x₀ x₁) (m : Shift y ∅ y') :
    Eligible cfg s α x₁.first y' x₁.now.snap (chosen x₁) := by
  refine ⟨⟨r.stable_subset.trans ((Flux.scope (want:=true) (base:=y.marks)).trans
    r.state.2.data.observed),?_,?_⟩,?_,?_⟩
  · intro i h
    rw [m.marks]
    exact (mem_filter.mp (r.stable_subset h)).2.2
  · rw [r.chosen_eq]
    exact r.near
  · rw [r.state.1]
    exact r.stable_subset.trans (Flux.scope (want:=true) (base:=y.marks))
  rw [r.state.1,m.marks]
  exact r.state.2.tag

theorem watch_open (m : Shift y ∅ y') (C : Finset I) :
    y.Open true (y'.watch C) := by
  obtain ⟨d,R,b,rfl⟩ := m
  exact Or.inr ⟨_,_,_,b,fun h => by contradiction,rfl⟩

structure Prepared (cfg : Solver T I K) (γ N : ℕ) (loc : Site T I K) (A : Mat (Axes T I) K)
    (α : I → ℤ) (y : Face T I K) (L : ℕ) (x : Memory T I K) : Prop where
  state : ∃ y', Mounted A α y' x ∧ y.Open true y'
  funded : Funded cfg γ N x.snap
  location : loc.accepts x.snap.tree
  clear : Clear x.snap.bank All x.snap.tree (2*L)

theorem Increased.final (r : Increased cfg γ N₀ A α y f s H x₀ x₁)
    (m : Shift y ∅ y') (u : Updated cfg γ N₀ loc A α y' s (chosen x₁) x₁.now.snap u₁)
    (l : 0 < L) (b : 8*L ≤ s) :
    Prepared cfg γ N₀ loc A α y L u₁ ∧ u₁.snap.saved.saved = x₁.bits ∧
      Observation y.marks u₁.marks f.saved.saved x₀.bits u₁.snap.saved.saved := by
  refine ⟨⟨⟨_,u.mounted,watch_open m _⟩,u.funded,u.location,u.spare _ l b⟩,
    congrArg Record.saved u.same,?_⟩
  rw [u.same,u.shown,m.marks,r.chosen_eq]
  exact Flux.observation r.stable

end
end FastLDMI.Tier.Tail
