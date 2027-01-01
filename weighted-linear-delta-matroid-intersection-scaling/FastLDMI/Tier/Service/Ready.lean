import FastLDMI.Tier.Service.Sizes

/-! # Two concrete policies with verified scale and frequency bounds -/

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

variable [DecidableEq K]
  {J₀ : Finset (Fin r.len)} {z₀ : Route.Locus policy j.events}

variable {γ : ℕ}

def entire (M : ℕ) : Policy := ⟨M,none⟩

def toDepth (M s : ℕ) : Policy := ⟨M,some s⟩

theorem more {l b : ℕ} (s : l ≤ b) : ExtendsPolicy (toDepth M₀ l) (toDepth M₀ b) := by
  refine ⟨rfl,fun i h _ g => ?_⟩
  have t := h _ rfl
  have u := Option.some.inj g
  rw [← u]
  exact t.trans (by exact_mod_cast s)

structure Provision (r : Axis (Axes T I)) (g : MM.Kernels) (ε S T₀ B C : ℝ)
    (N M u γ : ℕ) (tax : Tariff) : Prop where
  size : Size r.len N M u
  kernels : MM.Realizes g ε S T₀ B C
  coefficient : rate B C ε N ≤ γ
  projection : Payment tax γ N M

namespace Provision
variable (cfg : Provision r g₀ ε S₀ T₀ B₀ C₀ N₀ M₀ u' γ tax)
include cfg

theorem rates : Currency B₀ C₀ ε N₀ γ :=
  (currency cfg.kernels.schur.pos.le cfg.kernels.menu.pos.le cfg.kernels.positive.le _).raise cfg.coefficient

theorem width : r.len ≤ M₀^2 :=
  (Nat.le_of_succ_le (smaller (cfg.size.dense 0) (k:=r.len) le_rfl).1).trans cfg.size.cover

theorem all : Budget r (entire M₀) .dense g₀ ε S₀ T₀ B₀ C₀ N₀ r.len M₀ u' u' u' γ tax := by
  refine ⟨cfg.size.wide cfg.kernels,⟨?_,?_,cfg.width,Or.inl (r.length_eq.symm.le)⟩,
    cfg.rates,cfg.projection,cfg.size.dense _,le_rfl⟩
  · intro _ q; contradiction
  exact (by have := cfg.size.high; change 0 < M₀; omega)

theorem partialOpen (w : l ≤ M₀) :
    Budget r (toDepth M₀ l) .short g₀ ε S₀ T₀ B₀ C₀ N₀ (l+M₀) M₀ u'
      (depth (l+M₀)) (depth (l+M₀)) γ tax := by
  have h : l+M₀ ≤ 2*M₀ := by omega
  refine ⟨cfg.size.thin cfg.kernels h,⟨?_,?_,cfg.width,Or.inr ⟨_,rfl,?_⟩⟩,
    cfg.rates,cfg.projection,cfg.size.short h,le_rfl⟩
  · intro s y
    change some (l : ℤ) = some s at y
    rw [← Option.some.inj y]
    exact Int.ofNat_nonneg _
  · have := cfg.size.high
    change 0 < M₀; omega
  · change max 0 (l:ℤ) + M₀ ≤ ((l+M₀ : ℕ):ℤ); omega

end Provision


end
end FastLDMI.Tier.Service
