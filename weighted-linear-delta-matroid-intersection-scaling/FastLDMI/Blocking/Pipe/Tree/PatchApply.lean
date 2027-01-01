import FastLDMI.Blocking.Pipe.Tree.PatchClose

/-! Compacting masks, evaluating the deferred rank corrections and writing back require no dependence on the number of deferred corrections outside the selected square. -/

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

def applyAt (θ : MM.Kernels) (f : Fin m → Fin N) (A : Sq K N)
    (xs : List (Physical.Stroke N K)) :=
  let a := start f A
  let y := feed θ f xs a.value
  let z := write f (Matrix.of y.value.base) A
  Result.mk z.value (callWith 2+a.cost+callWith 4+y.cost+fetch1+callWith 3+z.cost+produce 1)

theorem apply_spec (a : Permit θ N q C) (p : 0 < m) (e : MM.Schur.Chosen w₀ f)
    (A : Sq K N) (xs : List (Physical.Stroke N K)) (u v : Fin N) :
    (applyAt θ f A xs).value u v =
    if u ∈ mask w₀ ∧ v ∈ mask w₀ then A u v + delta xs u v else A u v := by
  simp only [applyAt,write,Activation.lane,if_true]
  split
  next h =>
    obtain ⟨i,rfl⟩ := (e.range u).mp h.1
    obtain ⟨j,rfl⟩ := (e.range v).mp h.2
    rw [read_in e,if_pos (List.mem_finRange _),Matrix.of_apply]
    rw [feed_value a p f (by rw [start_eq];exact Nat.zero_le _)]
    simp [start_eq,Buffer.value,delta]
  next h => exact read_out e _ _ _ (not_and_or.mp h)

theorem apply_time (a : Permit θ N q C) (p : 0 < m) (e : MM.Schur.Chosen w₀ f)
    (A : Sq K N) (xs : List (Physical.Stroke N K)) :
    (applyAt θ f A xs).cost ≤ 900*C*(m*m) + 1400*C*(m*q*xs.length) := by
  have l := feed_time (xs:=xs) a p e.le f
    (u₀:=(start f A).value) (by rw [start_eq];exact Nat.zero_le _)
  have c := write_time' f (Matrix.of (feed θ f xs (start f A).value).value.base) A
  have u := Nat.le_mul_of_pos_left (m*m) a.charge
  have v := Nat.le_mul_of_pos_left m p
  simp only [applyAt,start_eq,callWith,sendArgs,fields,banked,List.length_nil,produce,fetch1,
    pass1,returnArgs,store1] at l c ⊢
  ring_nf at u v l c ⊢
  omega

end Patch

end
end FastLDMI.Blocking.Tree
