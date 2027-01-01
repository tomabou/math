import FastLDMI.Blocking.Pipe.Tier.LiteObserve

/-! Detect a rank-two slab or the scalar to eliminate on a flat slab. The second rank test streams the subtraction on its own slab only. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] {T₀ : Finset I}
variable {width depth : ℕ}

def rankProbe (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) : Result (Option I) :=
  let t := lastPair o H x y
  match t.value with
  | none => ⟨none,callWith 4+t.cost+test1+produce 1⟩
  | some k =>
    let v := if y k = 0 then y else later y x k
    let u := lastPair o H v v
    ⟨if u.value.isSome then some k else none,
      callWith 4+t.cost+readNode 2+2*directRow+test1+arith1+callWith 4+u.cost+
      test1+produce 2⟩

theorem rankProbe_ok (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :
    (rankProbe o H x y).value = probe o H x y := by
  simp only [rankProbe,lastPair_ok,probe]
  cases o.last H (Route.offer x) (Route.offer y) <;> rfl

theorem rankProbe_cost (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :
    (rankProbe o H x y).cost ≤ 260*(H.card+1) := by
  have k := lastPair_cost o H x y
  simp only [rankProbe]
  split
  · scalar_charges
  next i _ =>
    let v := if y i = 0 then y else later y x i
    have e := lastPair_cost o H v v
    simp only [v,directRow] at e ⊢
    scalar_charges

def quotient (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) : Result K :=
  let v := lastPair o H x x
  let z := match v.value with
    | none => 0
    | some i => y i / x i
  ⟨z,callWith 4+v.cost+readNode 2+2*directRow+arith1+produce 1⟩

theorem quotient_ok (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :
    (quotient o H x y).value = slope o H x y := by
  simp only [quotient,lastPair_ok,slope,spot]
  cases o.last H (Route.offer x) (Route.offer x) <;> rfl

theorem quotient_cost (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :
    (quotient o H x y).cost ≤ 150*(H.card+1) := by
  have k := lastPair_cost o H x x
  simp only [quotient,directRow]
  scalar_charges

theorem probe_here (h : probe o H x y = some k) : k ∈ H := by
  have a := o.peak_max (Kernel.mark K (H,x,y))
  unfold probe at h
  split at h
  · contradiction
  next i e =>
    dsimp only at h
    have hi : i = k := by split_ifs at h <;> simp_all only [Option.some.injEq] <;> contradiction
    rw [show o.peak (Kernel.mark K (H,x,y)) = some i from e] at a
    exact hi ▸ (mem_filter.mp a.1).1

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

