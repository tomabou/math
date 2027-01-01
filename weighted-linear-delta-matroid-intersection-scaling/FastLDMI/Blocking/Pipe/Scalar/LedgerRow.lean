import FastLDMI.Blocking.Pipe.Scalar.WallSweep

/-! Push one rectangular pivot term onto the single lane containing its pivot label. -/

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

def admit (x : Data ℓ N K) (p : Fin ℓ) (r : Physical.Stroke N K) :
    Data ℓ N K :=
  ⟨x.base,Function.update x.pending p (r::x.pending p)⟩

theorem admit_length (x : Data ℓ N K) (p j : Fin ℓ) (r : Physical.Stroke N K) :
    ((admit x p r).pending j).length =
      (x.pending j).length + if p=j then 1 else 0 := by
  by_cases e : j=p
  · subst j;simp [admit]
  simp [admit,e,Ne.symm e]

theorem admit_cell (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (p : Fin ℓ)
    (r : Physical.Stroke N K) (j i : Fin N) :
    cell l (admit x p r) j i =
      cell l x j i + if p=l.block j then r.1 i * r.2 j else 0 := by
  by_cases e : l.block j = p
  · subst p;simp [cell,admit,delta];abel
  simp [cell,admit,e,Ne.symm e]

theorem admit_mass (x : Data ℓ N K) (p : Fin ℓ) (r : Physical.Stroke N K) :
    mass (admit x p r) = mass x + 1 := by
  simp [mass,admit_length,sum_add_distrib]

def extend (l : Mosaic.Layout n ℓ N) (f : Fin k → Fin N)
    (a : Rect K N k) (b : Rect K k N) :
    Data ℓ N K → List (Fin k) → Result (Data ℓ N K)
  | x,[] => ⟨x,readNode 0+produce 1⟩
  | x,i::is =>
    let p := l.block (f i)
    let r := factorCell a b i
    let y := extend l f a b (admit x p r.value) is
    ⟨y.value,readNode 2+fetch1+arith1+callWith 3+r.cost+fields 2+fetch1+push1+
      store1+produce 2+callWith 6+y.cost+produce 1⟩

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
