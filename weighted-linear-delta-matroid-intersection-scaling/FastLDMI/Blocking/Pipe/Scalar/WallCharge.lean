import FastLDMI.Blocking.Pipe.Scalar.WallHeight

/-! Cost for the complete set of slab operations, including overflow tests on empty lanes. -/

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

variable {f : Fin k → Fin N} {a : Rect K N k} {b : Rect K k N}
    {is : List (Fin k)} {mask₀ : Flags N}

theorem amend_time (v : Permit θ N q C) (l : Mosaic.Layout n ℓ N) (h : Function.Injective f)
    (d : height x n) (g : n*n ≤ L + N*q*z) (a : Rect K N k) (b : Rect K k N) :
    (amend l θ z x f a b).cost + capital C N q (amend l θ z x f a b).value ≤
      capital C N q x + 2000*C*(ℓ*L) + 2300*C*(N*q*k) + 210*N := by
  have y := extend_depth l h d a b (List.nodup_finRange k)
  have p := (settle_spec v l y g).2.2
  obtain ⟨w,_,t⟩ := extend_bounds l x f a b (List.nodup_finRange k)
  simp only [capital,w,List.length_finRange] at p t
  have z₀ := v.positive
  have u := Nat.le_mul_of_pos_left k z₀
  have r := Nat.mul_le_mul_right k (Nat.le_mul_of_pos_right N v.root_pos)
  have e := Nat.le_mul_of_pos_left (N*q*k) v.charge
  simp only [amend,Activation.lane_time,Activation.lane,if_true,callWith,sendArgs,fields,
    fetch1,pass1,returnArgs,produce,store1,capital,test1,arith1,push1,formNode]
  ring_nf at e u r t p ⊢
  omega

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
