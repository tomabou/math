import FastLDMI.Tier.Request.Meter
import FastLDMI.Tier.Request.Dense
import FastLDMI.DTree.Admission.Release

/-! # Tail planner with coherent sparse and dense processors -/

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



structure Ready (cfg : Solver T I K) (N u γ : ℕ) : Prop where
  local_pick : Tier.Request.Local cfg.pick
  certified : ∃ ε S T' C D, DTree.Admission.Certified cfg ε S T' C D N u γ

theorem ready (K : Type) [Field K] [DecidableEq K]
    (a : Axis T) (b : Axis I) (r : Axis (Axes T I)) (s : Size r.len N₀ M₀ u')
    (real : MM.Realizes g₀ ε S₀ T₀ B₀ C₀) (v : DTree.Admission.price B₀ C₀ ε N₀ ≤ γ) :
    Ready (DTree.Admission.panel K a b r s.pos g₀ M₀) N₀ u' γ :=
  ⟨Tier.Request.local_picker _,_,_,_,_,_,DTree.Admission.certified K a b r s real v⟩

def unit (cfg : Solver T I K) (γ N : ℕ) := Service.fee γ N cfg.threshold

namespace Ready
variable (s : Ready cfg N₀ u' γ)
include s

theorem dimension : Size cfg.both.len N₀ cfg.threshold u' := by
  obtain ⟨_,_,_,_,_,h⟩ := s.certified
  exact h.dimension

theorem time : 0 < γ := by
  obtain ⟨_,_,_,_,_,h⟩ := s.certified
  exact h.time

theorem space : cfg.left.len + (cfg.right.len + cfg.right.len) + 1 ≤ N₀ := by
  obtain ⟨_,_,_,_,_,h⟩ := s.certified
  exact h.space

theorem overhead :
    γ*N₀^2 + 256*N₀ ≤ 257 * unit cfg γ N₀ * cfg.threshold := by
  obtain ⟨_,_,_,_,_,h⟩ := s.certified
  exact h.overhead

theorem check (a : Actual A α y f) (v : Numeric.Valid A' α B y) :
    (cfg.ask (display y f)).Ensures (fun z => z = true ↔ ¬ y.chart.stopped)
      (6 + γ*N₀^2) := by
  obtain ⟨_,_,_,_,_,s⟩ := s.certified
  obtain ⟨P,M,j,_⟩ := a.forest
  obtain ⟨h,paid⟩ := s.trial j
  refine ⟨h.trans (Service.success j (a.exact.change v) a.projects),?_⟩
  have plus {n m : ℕ} (a : n ≤ m) : 2+(2+(2+n)) ≤ 6+m := by omega
  exact plus paid

theorem small : 1000000*N₀ ≤ unit cfg γ N₀ := by
  have h : 0 < cfg.threshold := by have := s.dimension.high; omega
  unfold unit Service.fee
  have a : 1000000 ≤ 1200000*γ := by have := s.time; omega
  exact (Nat.mul_le_mul_right N₀ a).trans (Nat.le_mul_of_pos_right _ h)

theorem rate : 0 < unit cfg γ N₀ := by have := s.space; have := s.small; omega

theorem count : Fintype.card I ≤ N₀ := by rw [← cfg.right.length_eq]; have := s.space; omega

end Ready

end
end FastLDMI.Tier.Tail
