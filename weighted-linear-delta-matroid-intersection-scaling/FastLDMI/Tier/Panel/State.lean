import FastLDMI.Tier.Panel.Anchor
import FastLDMI.Tier.Entry

/-! # Physical state, its numerical interpretation and empty directories -/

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

structure Memory (T I K : Type) where
  active : Finset T
  price : T → ℤ
  marks : I → Mark
  snap : Install.Snapshot T I K

variable {u₁ u₂ : Memory T I K}

def display (y : Face T I K) (f : Install.Snapshot T I K) : Memory T I K :=
  ⟨y.chart.live,y.chart.price,y.marks,f⟩

def ordinary (y : Face T I K) (u : Store (Axes T I) K) : Install.Snapshot T I K :=
  ⟨Tier.exposed y.origin,.empty,u⟩

structure Actual (A : Mat (Axes T I) K) (α : I → ℤ) (y : Face T I K)
    (f : Install.Snapshot T I K) : Prop where
  exact : Anchor A y
  projects : f.saved.Projects α y
  available : Known f.saved f.bank
  forest : Certified A f.saved y.chart.live y.chart.price (weight α y.marks) f.bank f.tree

def Mounted (A : Mat (Axes T I) K) (α : I → ℤ) (y : Face T I K) (u : Memory T I K) :=
  u = display y u.snap ∧ Actual A α y u.snap

def Clean (f : Install.Snapshot T I K) := EmptyOn f.bank All

structure Ordinary (y : Face T I K) (u : Store (Axes T I) K) : Prop where
  forest : ∃ L, Forest (plant y.chart) All u L
  sign : Matched y.chart u.q

theorem start (a : Anchor A y) (b : Numeric.Valid A' α B y) (c : Ordinary y u₀) :
    Actual A α y (ordinary y u₀) := by
  obtain ⟨⟨_,x⟩,p⟩ := c
  obtain ⟨M,v,z⟩ := begin_tail x p b.origin.1 a.1 b.signs a.2
  refine ⟨a,⟨fun _ _ => Iff.rfl,by simp [ordinary,Tier.exposed]⟩,?_,⟨_,M,z,v⟩⟩
  intro i
  exact iff_of_true (mem_univ i) rfl

namespace Actual
variable (now : Actual A α y f)
include now

theorem empty (h : Clean f) : f.saved.visible = univ :=
  eq_univ_of_forall fun i => (now.available i).mpr (h _ trivial)

theorem origin (h : Clean f) : y.origin = f.saved.saved :=
  Record.Fits.exposed now.projects (now.empty h)

theorem finish (h : Clean f) (v : Numeric.Valid A' α B y) : Ordinary y f.tree := by
  obtain ⟨P,M,b,z⟩ := now.forest
  have k : Pivot A (Tier.target y.chart.live f.saved) y.chart.mat := by
    rw [Tier.target,← now.origin h]; exact now.exact.2
  have g : y.chart.Signed (weight α y.marks) f.saved.saved := by
    rw [← now.origin h]; exact v.signs
  have e := end_tail b z h now.exact.1 g k v.origin.1
  exact ⟨⟨_,e.1⟩,e.2⟩

theorem unspent (h : Clean f) : f.saved.offset = 0 := by
  obtain ⟨_,_,b,z⟩ := now.forest
  exact offset_zero b z h

theorem reset : Actual A α y.reset f :=
  ⟨now.exact,now.projects,now.available,now.forest⟩

end Actual

theorem Clean.credit (h : Clean f) (m γ N M : ℕ) : Accounted m γ N M f.bank 0 :=
  ⟨0,0,.free h,(stowed_zero ..).symm⟩


end
end FastLDMI.Tier.Panel
