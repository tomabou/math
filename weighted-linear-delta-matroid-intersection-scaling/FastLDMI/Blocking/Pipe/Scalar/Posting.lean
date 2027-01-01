import FastLDMI.Blocking.Pipe.Scalar.DriveBudget

/-! Receive fresh columns into the local store in their announced order. -/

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

def place (l : Mosaic.Layout n ℓ N) :
    List (Fin N) → List (Fin N → K) → Data ℓ N K → Result (Data ℓ N K)
  | [],_,x => ⟨x,readNode 0+produce 1⟩
  | _::_,[],x => ⟨x,readNode 2+readNode 0+produce 1⟩
  | j::js,w::ws,x =>
    let a := post l x j w
    let b := place l js ws a.value
    ⟨b.value,2*readNode 2+callWith 4+a.cost+callWith 4+b.cost+produce 1⟩

theorem place_size (l : Mosaic.Layout n ℓ N) (ids : List (Fin N))
    (cols : List (Fin N → K)) (x : Data ℓ N K) (p : Fin ℓ) :
    ((place l ids cols x).value.pending p).length = (x.pending p).length := by
  induction ids generalizing x cols with
  | nil => rfl
  | cons j js ih =>
    cases cols with
    | nil => rfl
    | cons w ws => exact (ih ws _).trans (post_size l x j w p)

theorem post_height (l : Mosaic.Layout n ℓ N) (p : height x z) (j : Fin N) (w : Fin N → K) :
    height (post l x j w).value z :=
  fun r => (post_size _ _ _ _ _).trans_le (p _)

theorem place_time (l : Mosaic.Layout n ℓ N) (ids : List (Fin N))
    (cols : List (Fin N → K)) (p : height x z) :
    (place l ids cols x).cost ≤ ids.length*(36*z+72)+15 := by
  induction ids generalizing cols x with
  | nil => simp only [place,List.length_nil,zero_mul];scalar_charges
  | cons j js ih =>
    cases cols with
    | nil => simp only [place];scalar_charges
    | cons w ws =>
      have a := ih ws (post_height l p j w)
      have b := post_time l x j w p
      simp only [place,List.length_cons,Nat.add_mul,one_mul]
      scalar_charges

theorem place_cell (l : Mosaic.Layout n ℓ N) (ids : List (Fin N)) (A : Table N K)
    (x : Data ℓ N K) (j i : Fin N) :
    cell l (place l ids (ids.map A) x).value j i = if j ∈ ids then A j i else cell l x j i := by
  induction ids generalizing x with
  | nil => simp [place]
  | cons u us ih =>
    simp only [place,List.map_cons,ih,post_cell,List.mem_cons]
    by_cases d : j = u <;> simp [d]

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
