import FastLDMI.Tier.Flux.Effect

/-! # Observations selected from a prefix of the real openings -/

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

def maskOf (want : Bool) (base : I → Mark) (o v : Finset I) :=
  if want then candidate base o v else ∅

def audit (base : I → Mark) (C w : Finset I) :=
  fun i => if i ∈ C then Chart.record base w i else base i

theorem scope : maskOf want base o₀ v₀ ⊆ o₀ ∆ v₀ := by
  intro i h
  cases want
  · simp [maskOf] at h
  have n := (mem_filter.mp (show i ∈ candidate base o₀ v₀ from h)).2.1
  by_cases x : i ∈ o₀ <;> by_cases y : i ∈ v₀ <;>
    simp [Bits.flag,mem_symmDiff,x,y] at n ⊢

theorem observation (h : Extends o₀ v₀ w₀) :
    Observation base (audit base (maskOf true base o₀ v₀) w₀) o₀ v₀ w₀ := by
  refine ⟨h,fun i p => ?_,fun i => ?_⟩
  · rw [audit,if_pos (show i ∈ maskOf true base o₀ v₀ from p)]
    rfl
  rw [audit]
  split
  · exact Or.inr (Mark.seen_update ..)
  · exact Or.inl rfl

theorem skipped (base : I → Mark) (o v w : Finset I) :
    audit base (maskOf false base o v) w = base := by
  funext i
  simp [audit,maskOf]

theorem consolidated (u : o₀ ∆ v₀ ⊆ C) (l : v₀ ∆ w₀ ⊆ C) :
    o₀ ∆ w₀ ⊆ C := by
  intro i n
  have g : i ∈ o₀ ∆ v₀ ∨ i ∈ v₀ ∆ w₀ := by
    simp only [mem_symmDiff] at n ⊢
    tauto
  exact g.elim (fun a => u a) (fun a => l a)

end
end FastLDMI.Tier.Flux
