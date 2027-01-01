import FastLDMI.Tier.Panel.Release

/-! # One unmarked consumption or a certified stopping test -/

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

structure Unmarked (A : Mat (Axes T I) K) (α : I → ℤ)
    (y : Face T I K) (f : Install.Snapshot T I K) (u : Memory T I K) : Prop where
  empty : Clean u.snap
  location : Location f.tree u.snap.tree
  numerical : ∃ y', Mounted A α y' u ∧ y.Consume false y'

theorem fallback (a : Actual A α y f) (n : Clean f) (h : y.chart.stopped) :
    Unmarked A α y f (display y f) :=
  ⟨n,⟨fun _ _ => Iff.rfl,fun u _ _ => u⟩,y,⟨rfl,a⟩,Or.inl ⟨h,rfl⟩⟩

theorem Full.unmarked (g : Full A α true y f u₁) : Unmarked A α y f u₁ := by
  obtain ⟨y',m,_,q⟩ := g.numerical
  exact ⟨g.empty,g.location,y',m,q rfl⟩

theorem single_time (s : Correct cfg N₀ u' γ) :
    (6+γ*N₀^2) + 1 + (2 + (64*(cfg.left.len+cfg.right.len+1) +
      Service.fee γ N₀ cfg.threshold * (cfg.threshold*u'))) ≤
        257 * Service.fee γ N₀ cfg.threshold * (cfg.threshold*(1+u')) := by
  have p := s.space
  have t := s.overhead
  have e : ∀ b m u : ℕ, 257*b*(m*(1+u)) = 257*b*m+257*(b*(m*u)) := by
    intro b m u; ring
  rw [e]
  omega

theorem single (s : Correct cfg N₀ u' γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (n : Clean f) :
    (cfg.single α (display y f)).Ensures (Unmarked A α y f)
      (257 * Service.fee γ N₀ cfg.threshold * (cfg.threshold*(1+u'))) := by
  unfold Solver.single
  apply (decided s a v).then_le (single_time s)
  rintro (_|_) goal
  · have t : y.chart.stopped := by by_contra h; exact Bool.false_ne_true (goal.mpr h)
    exact ⟨fallback a n t,by rw [test_time,if_neg (by decide),ref_time]; omega⟩
  have o := successful s a v n (goal.mp rfl)
  refine ⟨o.1.unmarked,?_⟩
  rw [test_time,if_pos rfl]
  exact Nat.add_le_add_left o.2 2


end
end FastLDMI.Tier.Panel
