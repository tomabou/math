import FastLDMI.Blocking.Pipe.Tier.Wage

/-! A reserve proof for all local queues. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}



namespace Cash
open Mosaic Wall
open Physical (Stroke)
variable {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {p : ℕ} {x : Wall.Data ℓ N K}
    {f : Fin k → Fin N} {sheet : Sheet N} {pkt : Physical.Packet K N}

theorem sweep_spec (a : Permit θ N q C) (l : Mosaic.Layout n ℓ N)
    (h : height x (2*n)) (g : n*n ≤ L + N*q*(2*z+1)) (ps : List (Fin ℓ)) :
    (∀ u v, l.block u = l.block v →
      cell l (sweep l θ z x ps).value u v = cell l x u v) ∧
    (∀ i, ((sweep l θ z x ps).value.pending i).length ≤ (x.pending i).length) ∧
    (∀ i ∈ ps, ((sweep l θ z x ps).value.pending i).length ≤ z) ∧
    (sweep l θ z x ps).cost + capital (2*C) N q (sweep l θ z x ps).value ≤
      capital (2*C) N q x + ps.length*(2000*C*L + 16*n+80)+6 := by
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

theorem settle_spec (a : Permit θ N q C) (l : Mosaic.Layout n ℓ N)
    (h : height x (2*n)) (g : n*n ≤ L + N*q*(2*z+1)) :
    (∀ u v, l.block u = l.block v →
      cell l (settle l θ z x).value u v = cell l x u v) ∧
    height (settle l θ z x).value z ∧
    (settle l θ z x).cost + capital (2*C) N q (settle l θ z x).value ≤
      capital (2*C) N q x + 2000*C*(ℓ*L) + 150*N := by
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


end Cash

end
end FastLDMI.Blocking.Tree.Tier
