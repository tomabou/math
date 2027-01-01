import FastLDMI.Blocking.Pipe.Tier.Tall

/-! Every requested row or column is obtained by a charged schedule of rectangular products. -/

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

def flatten (k N : ℕ) (vs : List (Fin N → K)) :=
  let x := pack vs
  let y := tabulate (Bound.given k) (fun j => tabulate (Bound.given N) (fun i =>
    Result.mk (if h : j.val < vs.length then x.value ⟨_,h⟩ i else 0)
      (test1+2*fetch1+pass1)))
  Result.mk (Matrix.of y.value) (callWith 1+x.cost+fields 2+callWith 2+y.cost+produce 1)

theorem flatten_ok (v : Fin k → Fin N → K) :
    (flatten k N (List.ofFn v)).value = Matrix.of v := by
  ext i j
  simp only [flatten,MM.tabulate_uniform,Matrix.of_apply,pack_value]
  rw [dif_pos (by simp)]
  simp [List.get_eq_getElem]

theorem flatten_time (vs : List (Fin N → K)) :
    (flatten k N vs).cost ≤ 100*(N*k+vs.length+k+1) := by
  have h := pack_cost vs
  simp only [flatten,MM.tabulate_uniform,MM.loopCost,callWith,fields,sendArgs,
    fetch1,store1,pass1,produce,returnArgs,test1]
  ring_nf
  omega

def columns (E : MM.Seed) (b a : ℕ) (u : Square N K) (f : Fin k → Fin N) :=
  let l := window N
  let x := Numeric.labels f
  let q := Numeric.fetch E b a u l.value x.value
  let y := flatten k N q.value
  Result.mk y.value (callWith 1+l.cost+callWith 1+x.cost+callWith 6+q.cost+
    callWith 3+y.cost+produce 1)

theorem values (v : Quick θ E b N q a C) (h : u.pending.length ≤ q)
    (f : Fin k → Fin N) :
    (columns E b a u f).value = Matrix.of fun i j => u.value j (f i) := by
  have x := fetch_spec v.table.ticket v.full.positive v.half.root_pos u (window N).value
    (List.ofFn f) le_rfl h
  simp only [columns,labels_value,x.1,window_value,List.map_ofFn,flatten_ok]
  rfl


end Tall

end
end FastLDMI.Blocking.Tree.Tier
