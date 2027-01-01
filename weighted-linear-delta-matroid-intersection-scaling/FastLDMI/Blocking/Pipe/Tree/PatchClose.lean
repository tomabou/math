import FastLDMI.Blocking.Pipe.Tree.PatchSquare

/-! Initialization and local patch costs with the compact panel indices supplied. -/

namespace FastLDMI.Blocking.Tree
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

namespace Patch
variable {f : Fin m → Fin N} {u₀ : Square m K} {xs : List (Physical.Stroke N K)}
  {w₀ : Flags N} {z₀ : Physical N K} {b₀ : Physical.Packet K N}

theorem write_time (f : Fin m → Fin N) (Y : Sq K m) (A : Sq K N) (l : List (Fin m)) :
    (writeMatrix f Y A (List.finRange m) l).cost ≤ (20*m+38)*l.length+5 := by
  induction l with
  | nil => simp only [writeMatrix,List.length_nil];scalar_charges
  | cons i l ih =>
    have h := row_time f (Y i) ((writeMatrix f Y A (List.finRange m) l).value (f i))
      (List.finRange m)
    rw [List.length_finRange] at h
    simp only [writeMatrix,List.length_cons,mul_add,mul_one]
    scalar_charges

def write (f : Fin m → Fin N) (Y : Sq K m) (A : Sq K N) :=
  let y := Activation.lane m true
  let z := writeMatrix f Y A y.value y.value
  Result.mk z.value (callWith 2+y.cost+callWith 5+z.cost+produce 1)

theorem write_time' (f : Fin m → Fin N) (Y : Sq K m) (A : Sq K N) :
    (write f Y A).cost ≤ 20*m*m + 45*m + 30 := by
  have u := write_time f Y A (List.finRange m)
  rw [List.length_finRange,add_mul] at u
  simp only [write,Activation.lane_time,Activation.lane,if_true]
  ring_nf at u ⊢
  scalar_charges

def start (f : Fin m → Fin N) (A : Sq K N) :=
  let y := tabulate (Bound.given m) fun i => tabulate (Bound.given m)
    fun j => Result.mk (A (f i) (f j)) (4*fetch1)
  Result.mk (Buffer.mk y.value ([] : List (Physical.Stroke m K)))
    (callWith 2+y.cost+formNode 0+produce 2)

theorem start_eq (f : Fin m → Fin N) (A : Sq K N) :
    start f A = ⟨⟨fun i j => A (f i) (f j),[]⟩,14+6*m+7*m*m⟩ := by
  simp only [start,MM.tabulate_uniform,MM.loopCost,Result.mk.injEq]
  refine ⟨trivial,?_⟩
  ring_nf
  scalar_charges

end Patch

end
end FastLDMI.Blocking.Tree
