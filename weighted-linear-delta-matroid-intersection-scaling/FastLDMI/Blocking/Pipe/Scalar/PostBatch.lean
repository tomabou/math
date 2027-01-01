import FastLDMI.Blocking.Pipe.Scalar.Posting

/-! The same columns serve as direct target columns and as fresh diagonal data. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : Processor} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

open Mosaic
open Physical (Stroke)
namespace Wall
variable {ℓ z : ℕ} {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {u v : Fin N} {i₀ i₁ : Fin n}
  {w : Fin N → K} {xs : List (Physical.Stroke N K)}
variable {x : Data ℓ N K}

theorem place_base (l : Mosaic.Layout n ℓ N) (ids : List (Fin N)) (A : Table N K)
    (x : Data ℓ N K) (j : Fin N) :
    (place l ids (ids.map A) x).value.base j = if j ∈ ids then A j else x.base j := by
  induction ids generalizing x with
  | nil => simp [place]
  | cons u us ih =>
    simp only [place,List.map_cons,ih,post,List.mem_cons,Function.update_apply]
    by_cases d : j = u <;> simp [d]

def fresh (l : Mosaic.Layout n ℓ N) (s : Processor) (b B : ℕ) (u : Buffer V W K)
    (a : Aperture N V W) (ids : List (Fin N)) (x : Data ℓ N K) :=
  let p := fetch s b B u a ids
  let y := place l ids p.value x
  Result.mk y.value (callWith 6+p.cost+callWith 4+y.cost+produce 1)

theorem fresh_spec (h : Coupon s b N j q t) (p : 0 < N) (r : 0 < j)
    (l : Mosaic.Layout n ℓ N) (u : Buffer V W K) (a : Aperture N V W)
    (ids : List (Fin N)) (x : Data ℓ N K) (d : u.pending.length ≤ q) :
    let w := (fresh l s b j u a ids x).value
    mass w = mass x ∧ (height x z → height w z) ∧
    (∀ i ∈ ids, w.base i = matrix u a i) ∧
    ∀ i v, cell l w i v = if i ∈ ids then matrix u a i v else cell l x i v := by
  have y := (fetch_spec h p r u a ids le_rfl d).1
  simp only [fresh,y]
  refine ⟨?_,fun t k => (place_size _ _ _ _ _).trans_le (t k),?_,place_cell l ids _ x⟩
  · unfold mass
    simp only [place_size]
  intro i n
  rw [place_base,if_pos n]

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
