import FastLDMI.Blocking.Pipe.Scalar.LanePrice

/-! Test a single slab and discharge its deferred updates exactly when its capacity is exceeded. -/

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

open Mosaic
open Physical (Stroke)
namespace Wall
variable {ℓ z : ℕ} {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {u v : Fin N} {i₀ i₁ : Fin n}
  {w : Fin N → K} {xs : List (Physical.Stroke N K)}
variable {x : Data ℓ N K}

def lease (l : Mosaic.Layout n ℓ N) (θ : MM.Kernels) (z : ℕ) (x : Data ℓ N K)
    (p : Fin ℓ) : Result (Data ℓ N K) :=
  let y := lengthRun (x.pending p)
  let f := 2*fetch1+callWith 1+y.cost+test1
  if z < y.value then
    let r := drain l θ x p
    ⟨r.value,f+callWith 4+r.cost+produce 1⟩
  else ⟨x,f+produce 1⟩

theorem lease_spec (a : Permit θ N q C) (l : Mosaic.Layout n ℓ N)
    (h : (x.pending j').length ≤ 2*n) (g : n*n ≤ L + N*q*z) :
    (∀ u v, l.block u = l.block v →
      cell l (lease l θ z x j').value u v = cell l x u v) ∧
    (∀ i, ((lease l θ z x j').value.pending i).length ≤ (x.pending i).length) ∧
    ((lease l θ z x j').value.pending j').length ≤ z ∧
    (lease l θ z x j').cost + capital C N q (lease l θ z x j').value ≤
      capital C N q x + 2000*C*L + 16*n+40 := by
  have u := length_time (x.pending j')
  simp only [lease,length_value]
  split
  · rename_i t
    refine ⟨fun _ _ d => drain_value a l h d,?_,by simp [drain_length],?_⟩
    · intro i
      rw [drain_length]
      split <;> omega
    have b := drain_time a l h t g
    unfold capital
    rw [←drain_mass l θ x j',mul_add]
    scalar_charges
  refine ⟨fun _ _ _ => rfl,fun _ => le_rfl,by simp only; omega,?_⟩
  scalar_charges

def sweep (l : Mosaic.Layout n ℓ N) (θ : MM.Kernels) (z : ℕ) :
    Data ℓ N K → List (Fin ℓ) → Result (Data ℓ N K)
  | x,[] => ⟨x,readNode 0+produce 1⟩
  | x,p::ps =>
    let y := lease l θ z x p
    let r := sweep l θ z y.value ps
    ⟨r.value,readNode 2+callWith 5+y.cost+callWith 5+r.cost+produce 1⟩

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
