import FastLDMI.Tier.Service.Ready

/-! # Exact chart coordinates at a mathematical realization -/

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

def Anchor (A : Mat (Axes T I) K) (y : Face T I K) :=
  Alt A ∧ Pivot A (axes (univ \ y.chart.live) y.origin) y.chart.mat

namespace Anchor
variable (q : Anchor A y)
include q

theorem origin (v : Alt y.chart.mat) : y.chart.Origin A y.origin := by
  refine ⟨v,fun t d => ?_⟩
  rw [Chart.valid,q.2.reg q.1 v,← axes_symmDiff]
  refine and_congr_right fun s => ?_
  rw [show (univ \ y.chart.live) ∆ t = univ \ y.chart.live ∪ t by
    ext i
    simp only [mem_symmDiff,mem_union,mem_sdiff,mem_univ]
    have g : i ∈ t → i ∈ y.chart.live := fun h => s h
    tauto]

theorem change (v : Numeric.Valid A' α B y) : Numeric.Valid A α B y := by
  have h := q.origin v.origin.1
  obtain ⟨d,u⟩ := v.complete
  have w := ((h.2 _ _).mp u).2
  rw [sdiff_union_of_subset (subset_univ _)] at w
  exact ⟨h,v.signs,v.lower,v.shape,v.odd,v.aligned,_,w⟩

theorem step (v : y.chart.Step t d R₀) : Anchor A (y.pivot R₀ t d) := by
  have p := q.2.comp v.pivot
  have e : (univ \ y.chart.live) ∆ t = univ \ (y.chart.live \ t) := by
    have s := v.chosen.1.1
    ext; grind
  rw [← axes_symmDiff,e] at p
  exact ⟨q.1,p⟩

theorem watch (d : Finset I) : Anchor A (y.watch d) := q

theorem opening (v : y.Open want y') : Anchor A y' := by
  rcases v with rfl|⟨_,_,s,w,_,rfl⟩
  · exact q
  exact (q.step w).watch s

theorem consume (v : y.Consume want y') : Anchor A y' := by
  rcases v with ⟨_,rfl⟩|⟨_,_,_,s,w,_,_,_,rfl⟩
  · exact q
  exact (q.step w).watch s

end Anchor

theorem unique_digits (h : y.chart.Signed (weight α y.marks) y.origin)
    (v : y.chart.Signed (weight β y.marks) y.origin) : α = β := by
  funext i
  have z := congrFun ((show y.chart.fee = _ from h).symm.trans v) i
  simp only [LDMI.change,weight,marked,Scaling.price] at z
  split_ifs at z <;> omega


end
end FastLDMI.Tier.Panel
