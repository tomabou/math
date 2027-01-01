import FastLDMI.Tier.Panel.Dense
import FastLDMI.Tier.Panel.Code

/-! # Full openings and terminal decisions as physical requests -/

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

structure Solver (T I K : Type) where
  left : Axis T
  right : Axis I
  both : Axis (Axes T I)
  pos : 0 < both.len
  fast : MM.Kernels
  threshold : ℕ
  probe : Probe T I K
  pick : Picker T I K

structure Correct (cfg : Solver T I K) (N u c : ℕ) : Prop where
  tariffs : ∃ S₀ T₀ B₀ C₀ ε tax, Provision cfg.both cfg.fast ε S₀ T₀ B₀ C₀ N cfg.threshold u c tax ∧
    Solves cfg.pick cfg.left cfg.right cfg.both (entire cfg.threshold) tax ∧ Fixed tax c N u
  trial : Answers cfg.probe cfg.left cfg.right cfg.both (c*N^2)

variable {cfg : Solver T I K}

namespace Correct
variable (s : Correct cfg N₀ u' γ)
include s

theorem dimension : Size cfg.both.len N₀ cfg.threshold u' := by
  obtain ⟨_,_,_,_,_,_,x,_⟩ := s.tariffs
  exact x.size

theorem time : 0 < γ := by
  obtain ⟨_,_,_,_,_,_,x,_⟩ := s.tariffs
  exact x.rates.positive

theorem space : cfg.left.len + (cfg.right.len + cfg.right.len) + 1 ≤ N₀ := by
  have e : cfg.both.len = cfg.left.len + (cfg.right.len + cfg.right.len) := by
    simp [Axis.length_eq,Axes]
  have t := s.dimension.large
  omega

theorem overhead : γ*N₀^2 + 256*N₀ ≤ 257 * fee γ N₀ cfg.threshold * cfg.threshold := by
  have t : 0 < N₀ := by have := s.dimension.large; omega
  have h := Nat.le_mul_of_pos_left (N₀^2) s.time
  have g : N₀ ≤ N₀^2 := Nat.le_self_pow (by decide) _
  have q : γ*N₀^2 ≤ fee γ N₀ cfg.threshold * cfg.threshold := by
    calc
      _ = γ*N₀*N₀ := by ring
      _ ≤ γ*N₀*cfg.threshold^2 := Nat.mul_le_mul_left _ s.dimension.cover
      _ ≤ _ := by unfold Service.fee; ring_nf; omega
  rw [Nat.mul_assoc 257]
  omega

end Correct

variable [DecidableEq K]

def Solver.ask (cfg : Solver T I K) (u : Memory T I K) := do
  let a ← ref u.active
  let s ← ref u.snap
  let t ← ref s.tree
  cfg.probe cfg.left cfg.right cfg.both a t

def Solver.full (cfg : Solver T I K) (α : I → ℤ) (want : Bool) (u : Memory T I K) := do
  let U ← ref u.active
  let p ← ref u.price
  let m ← ref u.marks
  let f ← ref u.snap
  let w ← Flux.weights cfg.right α m
  let a ← Service.run cfg.left cfg.right cfg.both cfg.pos cfg.fast .dense cfg.both.len
    cfg.pick (entire cfg.threshold) want U p w f
  install cfg.left u a

def Solver.single (cfg : Solver T I K) (α : I → ℤ) (u : Memory T I K) := do
  let b ← cfg.ask u
  test b (fun _ => cfg.full α true u) (fun _ => ref u)


end
end FastLDMI.Tier.Panel
