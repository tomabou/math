import FastLDMI.Blocking.Pipe.Tier.FrontCold

/-! Counted splitting, replacement of a list prefix, and a single correction read. -/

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



namespace Front
open Mosaic Wall
open Physical (Stroke)
variable {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {p : ℕ} {x : Wall.Data ℓ N K}
    {f : Fin k → Fin N} {sheet : Sheet N} {pkt : Physical.Packet K N}

variable {u₀ : Physical N K} {i₀ i₁ : Fin N}
    {tail : Wall.Data ℓ N K} {xs ys zs : List (Physical.Stroke N K)}
    {ix : List (Fin N)}

def chop {V : Type} : ℕ → List V → Result (List V × List V)
  | 0, xs => ⟨([],xs),test1+formNode 0+produce 2⟩
  | _+1, [] => ⟨([],[]),test1+readNode 0+2*formNode 0+produce 2⟩
  | n+1, x::xs =>
    let a := chop n xs
    ⟨(x::a.value.1,a.value.2),test1+readNode 2+arith1+callWith 2+a.cost+fields 2+
      formNode 2+produce 2⟩

theorem chopped {V : Type} (h : ℕ) (xs : List V) :
    (chop h xs).value = (xs.take h,xs.drop h) ∧ (chop h xs).cost ≤ 35*h + 20 := by
  induction h generalizing xs with
  | zero => exact ⟨rfl,by simp only [chop];scalar_charges⟩
  | succ h ih =>
    cases xs with
    | nil => exact ⟨rfl,by simp only [chop];scalar_charges⟩
    | cons x xs =>
      obtain ⟨e,t⟩ := ih xs
      exact ⟨by rw [chop,e];rfl,by simp only [chop];scalar_charges⟩

def adjust (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ) (ys : List (Stroke N K))
    (j i : Fin N) :=
  let w := chop h (x.pending (l.block j))
  let a := Buffer.dot i j (x.base j i) w.value.1
  let b := Buffer.dot i j 0 ys
  Result.mk (a.value-b.value) (fields 2+fetch1+arith1+callWith 2+w.cost+fields 2+2*fetch1+
    2*callWith 4+a.cost+b.cost+arith1+produce 1)

theorem adjusted (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ) (ys : List (Stroke N K))
    (j i : Fin N) :
    (adjust l x h ys j i).value = x.base j i + head l x h i j - delta ys i j ∧
    (adjust l x h ys j i).cost ≤ 120*(h+ys.length+1) := by
  obtain ⟨e,w⟩ := chopped h (x.pending (l.block j))
  simp only [adjust,e,Power.dot_eq,head,zero_add,List.length_take,Power.dotStep]
  exact ⟨trivial,by scalar_charges⟩


end Front

end
end FastLDMI.Blocking.Tree.Tier
