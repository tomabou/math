import FastLDMI.Blocking.Pipe.Tier.Forward

/-! Physical batches. One N by q by a multiplication, with a² = q and q² = N, costs O(Nq). -/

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


namespace Tall
variable {u : Square N K} {E : MM.Seed} {f : Fin k → Fin N} {c₀ : ℕ}
  {x : Physical N K} {s : Latch (Fin N)} {p : ℕ} {m₀ : Flags N}

structure Quick (θ : MM.Kernels) (E : MM.Seed) (b N q a C : ℕ) : Prop where
  full : Permit θ N q C
  half : Permit θ q a C
  table : TileRule E b N a q (C*(N*q))

theorem price (w : Quick θ E b N q a C) (h₀ : 0 < k) (h : k ≤ q) : Sweep.Price θ K k a C :=
  Sweep.offered w.half h₀ h

def window (N : ℕ) :=
  let l := tabulate (Bound.given N) (fun i => Result.mk
    (Port.mk i 0 1) (2*pass1+produce 3))
  let r := tabulate (Bound.given N) (fun i => Result.mk
    (Numeric.Query.mk i 1) (pass1+produce 2))
  Result.mk (Aperture.mk l.value r.value) (2*callWith 2+l.cost+r.cost+produce 2)

theorem window_value (u : Square N K) :
    matrix u (window N).value = fun j i => u.value i j := by
  funext j i
  simp [matrix,window,MM.tabulate_uniform,cell,opens]

def transpose (u : Square N K) :=
  let t := walk (fun x : Physical.Stroke N K => Result.mk x.swap (fields 2+produce 2)) u.pending
  Result.mk (Buffer.mk (fun j i => u.base i j) t.value)
    (fields 2+callWith 2+t.cost+pass1+produce 2)

theorem transpose_ok (u : Square N K) :
    (transpose u).value.pending.length = u.pending.length ∧
    (transpose u).value.value = fun i j => u.value j i := by
  refine ⟨by simp [transpose],?_⟩
  funext i j
  simp [transpose,walk_value,Buffer.value,delta,List.map_map,Function.comp_def,mul_comm]

theorem transpose_cost (u : Square N K) : (transpose u).cost ≤ 50*(u.pending.length+1) := by
  have v := walk_cost (fun x : Physical.Stroke N K => Result.mk x.swap (fields 2+produce 2))
    u.pending (n:=10) (fun _ _ => by change fields 2+produce 2 ≤ 10;decide)
  simp only [transpose,fields,fetch1,produce,pass1,returnArgs,store1] at v ⊢
  scalar_charges


end Tall

end
end FastLDMI.Blocking.Tree.Tier
