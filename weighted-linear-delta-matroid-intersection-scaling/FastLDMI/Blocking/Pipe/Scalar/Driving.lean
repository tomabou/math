import FastLDMI.Blocking.Pipe.Scalar.MinorInverse

/-! The product with the compact inverse is precisely the simultaneous row operation. -/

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

def gain (K : Type) [Field K] (σ τ i j : Fin N) : K :=
  if j=σ ∨ j=τ then 0 else if i=j then 1 else 0

def panel (f : Fin k → Fin N) (A : Table N K) (a b : Fin N → K)
    (σ τ : Fin N) : Rect K N k :=
  Matrix.of fun i j => gain K σ τ i (f j) - target A a b σ τ (f j) i

def rise (f : Fin k → Fin N) (Y : Rect K N k) (i : Fin N) :=
  (fun j => if i=j then (1:K) else 0) + scatter f (Y i)

theorem rise_value (f : Fin k → Fin N) (Y : Rect K N k) (i : Fin N) (w : Fin N → K) :
    rise f Y i ⬝ᵥ w = w i + ∑ j, Y i j * w (f j) := by
  rw [rise,add_dotProduct,scatter_dot]
  simp [dotProduct,ite_mul]

theorem rise_chosen (h : Function.Injective f) (Y : Rect K N k) (i : Fin N) (j : Fin k) :
    rise f Y i (f j) = (if i=f j then 1 else 0) + Y i j := by
  rw [rise,Pi.add_apply,scatter_at h]

theorem rise_at (h : Selected f S P σ τ)
    (e : Y * square f A a b σ τ = panel f A a b σ τ) (i j : Fin N) (m : j ∈ P) :
    rise f Y i ⬝ᵥ target A a b σ τ j = gain K σ τ i j := by
  obtain ⟨v,rfl⟩ := (h.range _).mp m
  have r := congrArg (fun B : Rect K N k => B i v) e
  rw [rise_value]
  simp only [Matrix.mul_apply,square,panel,Matrix.of_apply] at r
  rw [r,add_sub_cancel]

theorem rise_dual (h : Selected f S P σ τ)
    (e : Y * square f A a b σ τ = panel f A a b σ τ) : Dual A S P a b (rise f Y) := by
  refine ⟨fun i j n => ?_,fun i j m => ?_,fun i => ?_,fun i => ?_⟩
  · rw [rise,Pi.add_apply,scatter_off h _ j n,add_zero]
  · obtain ⟨m,n⟩ := mem_sdiff.mp m
    have y : j ≠ σ := fun y => n (y.symm ▸ h.first.2)
    have z : j ≠ τ := fun y => n (y.symm ▸ h.second.2)
    simpa [target,gain,y,z] using rise_at h e i j m
  · simpa [target,gain] using rise_at h e i σ h.first.1
  simpa [target,gain,h.distinct.symm] using rise_at h e i τ h.second.1

end Drive

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
