import FastLDMI.Blocking.Pipe.Scalar.WallCharge

/-! Explicitly name the two target columns by the two selected source labels. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

open scoped Matrix
namespace Drive
variable {f : Fin k → Fin N} {mask₀ : Flags N} {σ τ u v : Fin N}
    {S P T : Finset (Fin N)} {A D : Table N K} {a b : Fin N → K}
    {H G : Sq K k} {Y : Rect K N k}

structure Selected (f : Fin k → Fin N) (S P : Finset (Fin N)) (σ τ : Fin N) : Prop where
  injective : Function.Injective f
  range : ∀ i, i ∈ P ↔ ∃ j, f j = i
  sources : P ∩ S = {σ,τ}
  distinct : σ ≠ τ

namespace Selected
variable (h : Selected f S P σ τ)
include h

theorem first : σ ∈ P ∧ σ ∈ S :=
  mem_inter.mp (show σ ∈ P ∩ S by simp [h.sources])

theorem second : τ ∈ P ∧ τ ∈ S :=
  mem_inter.mp (show τ ∈ P ∩ S by simp [h.sources])

theorem transit (e : u ∈ P) (d : u ≠ σ) (z : u ≠ τ) : u ∈ P \ S := by
  refine mem_sdiff.mpr ⟨e,fun n => ?_⟩
  have : u ∈ P ∩ S := mem_inter.mpr ⟨e,n⟩
  simp [h.sources,d,z] at this

theorem positive : 0 < k := by
  obtain ⟨j,_⟩ := (h.range _).mp h.first.1
  exact Nat.zero_lt_of_lt j.isLt

theorem mem (j : Fin k) : f j ∈ P := (h.range _).mpr ⟨_,rfl⟩

theorem le : k ≤ N := by simpa using Fintype.card_le_of_injective f h.injective

end Selected

def target (A : Table N K) (a b : Fin N → K) (σ τ j : Fin N) :=
  if j=σ then a else if j=τ then b else A j

def square (f : Fin k → Fin N) (A : Table N K) (a b : Fin N → K)
    (σ τ : Fin N) : Sq K k :=
  Matrix.of fun i j => target A a b σ τ (f j) (f i)

def scatter (f : Fin k → Fin N) (w : Fin k → K) :=
  w ᵥ* (selector K f)ᵀ

theorem scatter_at (h : Function.Injective f) (w : Fin k → K) (i : Fin k) :
    scatter f w (f i) = w i := by
  simp [scatter,Matrix.vecMul,selector,dotProduct,h.eq_iff,mul_ite]

theorem scatter_off (h : Selected f S P σ τ) (w : Fin k → K) : Supp P (scatter f w) := by
  intro i n
  simp [scatter,Matrix.vecMul,selector,dotProduct,
    show ∀ j, i ≠ f j from fun j r => n (r.symm ▸ h.mem j)]

theorem scatter_dot (f : Fin k → Fin N) (w : Fin k → K) (x : Fin N → K) :
    scatter f w ⬝ᵥ x = ∑ j, w j * x (f j) := by
  rw [scatter,←Matrix.dotProduct_mulVec]
  simp [selector,Matrix.mulVec,dotProduct,ite_mul]

end Drive

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
