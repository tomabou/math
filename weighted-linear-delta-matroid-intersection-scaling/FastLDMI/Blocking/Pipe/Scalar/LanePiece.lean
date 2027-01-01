import FastLDMI.Blocking.Pipe.Scalar.StampTile

/-! The compact submatrix and local portion of each deferred factor, read only at a flush. -/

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

def cropped (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (r : Physical.Stroke N K) :
    Physical.Stroke n K := (fun i => r.1 (l.site p i),fun j => r.2 (l.site p j))

def crop (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (r : Physical.Stroke N K) :=
  let a := tabulate (Bound.given n) (fun i =>
    Result.mk (r.1 (l.site p i)) (2*arith1+fetch1))
  let b := tabulate (Bound.given n) (fun i =>
    Result.mk (r.2 (l.site p i)) (2*arith1+fetch1))
  Result.mk (a.value,b.value) (fields 2+2*callWith 2+a.cost+b.cost+produce 2)

theorem crop_eq (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (r : Physical.Stroke N K) :
    crop l p r = ⟨cropped l p r,12*n+23⟩ := by
  simp only [crop,MM.tabulate_uniform,Result.mk.injEq]
  refine ⟨rfl,?_⟩
  unfold MM.loopCost
  scalar_charges

def cut (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (x : Data ℓ N K) : Square n K :=
  ⟨fun i j => x.base (l.site p j) (l.site p i),(x.pending p).map (cropped l p)⟩

def load (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (x : Data ℓ N K) : Result (Square n K) :=
  let a := tabulate (Bound.given n) fun i =>
    tabulate (Bound.given n) fun j =>
      Result.mk (x.base (l.site p j) (l.site p i)) (4*arith1+2*fetch1)
  let b := walk (crop l p) (x.pending p)
  ⟨⟨a.value,b.value⟩,fields 2+fetch1+2*callWith 2+a.cost+b.cost+produce 2⟩

theorem load_value (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (x : Data ℓ N K) :
    (load l p x).value = cut l p x := by
  simp only [load,MM.tabulate_uniform,walk_value,crop_eq];rfl

theorem cut_len (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (x : Data ℓ N K) :
    (cut l p x).pending.length = (x.pending p).length := List.length_map _

theorem cut_cell (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (x : Data ℓ N K) (i j : Fin n) :
    (cut l p x).value i j = cell l x (l.site p j) (l.site p i) := by
  simp only [cut,Buffer.value,delta,List.map_map,cell,l.block_site]
  rfl

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
