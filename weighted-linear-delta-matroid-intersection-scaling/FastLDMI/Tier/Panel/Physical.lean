import FastLDMI.Tier.Panel.State

/-! # Numerical pivot represented by a successful physical request -/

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

def remainder (p : T → ℤ) (t : Finset T) := fun i => if i ∈ t then 0 else p i

def next (u : Memory T I K) (t : Finset T) (f : Install.Snapshot T I K) : Memory T I K :=
  ⟨u.active \ t,remainder u.price t,u.marks,f⟩

theorem next_empty (v : Memory T I K) (f : Install.Snapshot T I K) :
    next v ∅ f = {v with snap:=f} := by
  have e : remainder v.price ∅ = v.price := by funext i; simp [remainder]
  simp [next,e]

def Shift (y : Face T I K) (t : Finset T) (y' : Face T I K) :=
  ∃ d R, y.chart.Step t d R ∧ y' = y.pivot R t d

namespace Shift
variable (move : Shift y t y')
include move

theorem identity (h : t = ∅) : y.Open false y' := by
  obtain ⟨d,R,b,rfl⟩ := move
  subst t
  exact Or.inr ⟨_,_,∅,b,fun _ => rfl,(Face.watch_empty _).symm⟩

theorem consumed (h : t.card = 2) : y.Consume false y' := by
  obtain ⟨d,R,b,rfl⟩ := move
  exact Or.inr ⟨_,_,_,∅,b,h,empty_subset _,fun _ => rfl,(Face.watch_empty _).symm⟩

theorem marks : y'.marks = y.marks := by obtain ⟨_,_,_,rfl⟩ := move; rfl

theorem shown (f g : Install.Snapshot T I K) :
    next (display y f) t g = display y' g := by obtain ⟨_,_,_,rfl⟩ := move; rfl

theorem valid (v : Numeric.Valid A α B y) : Numeric.Valid A α B y' := by
  obtain ⟨_,_,h,rfl⟩ := move
  exact v.pivot h

theorem certify (h : Certified A f.saved (y.chart.live \ t) y.chart.price
    (weight α y.marks) f.bank f.tree) :
    Certified A f.saved y'.chart.live y'.chart.price (weight α y'.marks) f.bank f.tree := by
  obtain ⟨_,_,_,rfl⟩ := move
  obtain ⟨P,M,s,c⟩ := h
  refine ⟨P,M,⟨s.sheet,s.input,s.seen,s.correct,?_,s.orient⟩,c⟩
  intro i x
  have eq := s.price i x
  change f.tree.q (inl i) = -(2 * (if i ∈ t then 0 else y.chart.price i))
  rw [if_neg (mem_sdiff.mp x).2]
  exact eq

end Shift

theorem pivot (v : Numeric.Valid A' α B y) (h : Actual A α y f)
    (z : Effect policy A f.saved y.chart.live t y.chart.price (weight α y.marks) g)
    (scope : t ⊆ y.chart.live) :
    ∃ y', Shift y t y' ∧ Actual A α y' g := by
  obtain ⟨R,d,a,w⟩ := Record.lift h.projects (h.exact.change v) scope z.value z.data.available
  have m : Shift y t (y.pivot R t d) := ⟨_,_,a,rfl⟩
  exact ⟨_,m,h.exact.step a,w,z.reading.free,m.certify z.certified⟩


end
end FastLDMI.Tier.Panel
