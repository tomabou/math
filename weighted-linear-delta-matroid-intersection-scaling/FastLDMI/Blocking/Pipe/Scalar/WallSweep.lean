import FastLDMI.Blocking.Pipe.Scalar.Lease

/-! Iterating the overflow test preserves the entire diagonal and its available surplus. -/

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

theorem sweep_spec (a : Permit θ N q C) (l : Mosaic.Layout n ℓ N)
    (h : height x (2*n)) (g : n*n ≤ L + N*q*z) (ps : List (Fin ℓ)) :
    (∀ u v, l.block u = l.block v →
      cell l (sweep l θ z x ps).value u v = cell l x u v) ∧
    (∀ i, ((sweep l θ z x ps).value.pending i).length ≤ (x.pending i).length) ∧
    (∀ i ∈ ps, ((sweep l θ z x ps).value.pending i).length ≤ z) ∧
    (sweep l θ z x ps).cost + capital C N q (sweep l θ z x ps).value ≤
      capital C N q x + ps.length*(2000*C*L + 16*n+80)+6 := by
  induction ps generalizing x with
  | nil =>
    refine ⟨fun _ _ _ => rfl,fun _ => le_rfl,by simp,?_⟩
    simp only [sweep,List.length_nil,zero_mul]
    scalar_charges
  | cons p ps ih =>
    obtain ⟨e,w,s,t⟩ := lease_spec a l (h p) g
    obtain ⟨u,v,o,b⟩ := ih (x:=(lease l θ z x p).value) (fun i => (w i).trans (h i))
    simp only [sweep,List.length_cons,Nat.add_mul,one_mul]
    refine ⟨fun j i d => (u _ _ d).trans (e _ _ d),fun i => (v i).trans (w i),?_,?_⟩
    · intro i m
      rcases List.mem_cons.mp m with rfl|y
      · exact (v _).trans s
      exact o _ y
    scalar_charges

def settle (l : Mosaic.Layout n ℓ N) (θ : MM.Kernels) (z : ℕ) (x : Data ℓ N K) :=
  let y := Activation.lane ℓ true
  let r := sweep l θ z x y.value
  Result.mk r.value (callWith 2+y.cost+callWith 5+r.cost+produce 1)

theorem settle_spec (a : Permit θ N q C) (l : Mosaic.Layout n ℓ N)
    (h : height x (2*n)) (g : n*n ≤ L + N*q*z) :
    (∀ u v, l.block u = l.block v →
      cell l (settle l θ z x).value u v = cell l x u v) ∧
    height (settle l θ z x).value z ∧
    (settle l θ z x).cost + capital C N q (settle l θ z x).value ≤
      capital C N q x + 2000*C*(ℓ*L) + 150*N := by
  obtain ⟨e,_,v,c⟩ := sweep_spec a l h g (Activation.lane ℓ true).value
  refine ⟨e,fun i => v i (by simp [Activation.lane]),?_⟩
  rw [Activation.lane_length] at c
  have b := (Nat.le_mul_of_pos_left ℓ l.positive).trans l.covers.le
  have y := a.positive
  have u := l.covers
  simp only [settle,Activation.lane_time,fields,callWith,produce,sendArgs,pass1,returnArgs,
    store1,fetch1]
  ring_nf at c u ⊢
  omega

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
