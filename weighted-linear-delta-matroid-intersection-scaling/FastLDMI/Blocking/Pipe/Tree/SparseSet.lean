import FastLDMI.Blocking.Pipe.Tree.SupplyAll

/-! Materialization of the increasing sparse list used by balanced splitting. -/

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

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

def enumerate (S : Finset (Fin N)) : List (Fin N) → Result (List (Fin N))
  | [] => ⟨[],readNode 0+produce 1⟩
  | i::is =>
    let y := enumerate S is
    if i ∈ S then
      ⟨i::y.value,readNode 2+fetch1+test1+callWith 2+y.cost+formNode 2+produce 1⟩
    else ⟨y.value,readNode 2+fetch1+test1+callWith 2+y.cost+produce 1⟩

theorem enumerate_spec (S : Finset (Fin N)) (l : List (Fin N)) :
    (enumerate S l).value = l.filter (fun i => decide (i ∈ S)) ∧
    (enumerate S l).cost ≤ 32*l.length + 10 := by
  induction l with
  | nil =>
    simp only [enumerate,List.filter_nil,List.length_nil]
    exact ⟨trivial,by scalar_charges⟩
  | cons x l ih =>
    obtain ⟨e,w⟩ := ih
    by_cases p : x ∈ S
    · simp only [enumerate,if_pos p,e,List.length_cons,List.filter_cons,p,decide_true,↓reduceIte]
      exact ⟨trivial,by scalar_charges⟩
    · simp only [enumerate,if_neg p,List.length_cons,List.filter_cons,decide_eq_false p,↓reduceIte]
      exact ⟨e,by scalar_charges⟩

theorem enumerate_time (axis : Axis (Fin N)) (S : Finset (Fin N)) :
    (enumerate S axis.indices).cost ≤ 32*N+10 := by
  have e : axis.indices.length = N := by simpa [Axis.len] using axis.length_eq
  simpa [e] using (enumerate_spec S axis.indices).2

end
end FastLDMI.Blocking.Tree
