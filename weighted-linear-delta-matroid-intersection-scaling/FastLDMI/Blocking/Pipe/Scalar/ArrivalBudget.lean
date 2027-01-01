import FastLDMI.Blocking.Pipe.Scalar.PostBatch

/-! The extra writes for a fresh column are covered by its rectangular reading charge. -/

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

theorem fresh_time (h : Coupon s b N j q t) (p : 0 < N) (r : 0 < j)
    (l : Mosaic.Layout n ℓ N) (u : Buffer V W K) (a : Aperture N V W)
    (ids : List (Fin N)) (x : Data ℓ N K) (d : u.pending.length ≤ q) (g : height x N) :
    (fresh l s b j u a ids x).cost*j ≤ 226000*t*(ids.length+j) := by
  have y := (fetch_spec h p r u a ids le_rfl d).2
  have v := Nat.mul_le_mul_right j (place_time l ids (fetch s b j u a ids).value g)
  have w := Nat.mul_le_mul_right ids.length h.area
  have m := (Nat.le_mul_of_pos_left j p).trans h.area
  have k := Nat.mul_le_mul_right ids.length (Nat.le_mul_of_pos_left j p)
  have o := Nat.le_mul_of_pos_right t r
  simp only [fresh,callWith,sendArgs,pass1,fields,produce,returnArgs,store1,fetch1]
  ring_nf at y v w k o ⊢
  omega

def blank (K : Type) [Zero K] (N ℓ : ℕ) : Result (Data ℓ N K) :=
  let y := tabulate (Bound.given N) fun _ =>
    tabulate (Bound.given N) fun _ => Result.mk (0 : K) pass1
  let z := tabulate (Bound.given ℓ) fun _ =>
    Result.mk ([] : List (Physical.Stroke N K)) pass1
  ⟨⟨y.value,z.value⟩,2*callWith 2+y.cost+z.cost+produce 2⟩

theorem blank_height (K : Type) [Field K] (z N ℓ : ℕ) :
    height (blank K N ℓ).value z := by
  simp [height,blank,MM.tabulate_uniform]

theorem blank_capital (K : Type) [Field K] (C N ℓ q : ℕ) :
    capital C N q (blank K N ℓ).value = 0 := by
  simp [capital,mass,blank,MM.tabulate_uniform]

theorem blank_time (K : Type) [Field K] (p : 0 < N) (l : Mosaic.Layout n ℓ N) :
    (blank K N ℓ).cost ≤ 45*(N*N) := by
  have b := (Nat.le_mul_of_pos_left ℓ l.positive).trans l.covers.le
  have d := Nat.le_mul_of_pos_left N p
  simp only [blank,MM.tabulate_uniform,MM.loopCost,callWith,sendArgs,pass1,fields,produce,
    returnArgs,store1,fetch1]
  ring_nf at d ⊢
  omega

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
