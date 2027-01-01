import FastLDMI.Audit.StrictScalars.Primitive
import FastLDMI.Arms.Dag.Part
import FastLDMI.Execution.Steps.Micro

/-! # Use the scalar quotient once in both the expression and the row

The row is masked by the earlier endpoint program. The guarded operation
uses the three ticks reserved for Op.div, followed by one negation.
Both array kernels execute under runMicro. -/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
set_option maxRecDepth 2800

namespace FastLDMI.Audit.StrictScalars.Dual
open LDMI Arms Arms.Dag Steps
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K] {z : K → Bool}

def quotient (z : K → Bool) (a b : K) : Evaluation K :=
  if z b then ⟨0,[.zero,.branch,.literal]⟩
  else ⟨a/b,[.zero,.branch,.divide]⟩

theorem quotient_eq (h : ZeroOracle z) (d : Order I) (a b : K) :
    (quotient z a b).Emits (a/b) (Arms.Dag.Op.cost d (.div : Arms.Dag.Op I K)) := by
  unfold quotient
  split
  · rename_i hb
    rw [(h _).mp hb,div_zero]
    exact ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem quotient_legal (h : ZeroOracle z) (a b : K) :
    Steps.Event.divide ∈ (quotient z a b).events → b ≠ 0 := by
  by_cases e : z b = true
  · simp [quotient,e]
  exact fun _ f => e ((h b).mpr f)

def mask (d : Order I) (x : Symbol I K) (t : Finset I) : Evaluation (Symbol I K) :=
  let b := runMicro (Kernel.block K d.axis) (x.r,t)
  ⟨⟨x.f,x.e,b.value⟩,b.events⟩

theorem mask_eq (d : Order I) (x : Symbol I K) (t : Finset I) :
    (mask d x t).Emits (x.mask t) (Arms.Dag.Op.cost d (.block x t)) := by
  obtain ⟨v,q⟩ := micro_exact (Kernel.block K d.axis) (x.r,t)
  simp only [mask,Evaluation.Emits,v,q]
  exact ⟨rfl,rfl⟩

def run (z : K → Bool) (d : Order I) (A : Finset I) (u y : Symbol I K) (k : I) :
    Evaluation (Symbol I K × Bool) :=
  let q := quotient z (u.r k) (y.r k)
  let c := -q.value
  let f := u.f + c*y.f
  let e : Term I K := .mix 1 u.e c y.e
  let r := runMicro (Kernel.axpy K d.axis) (u.r,c,y.r)
  let b := runMicro (Kernel.active K d.axis) (A,f,r.value)
  let header : List Steps.Event := [.fetch,.fetch]
  let body : List Steps.Event := [.field,.load,.load,.field,.field,.load,.load,
    .store,.store,.store,.store,.store]
  ⟨(⟨f,e,r.value⟩,b.value),
    header ++ q.events ++ body ++ r.events ++ [.store,.store,.store] ++ b.events ++ [.jump]⟩

def test (A : Finset I) (x : Symbol I K) : Bool :=
  decide (x.f ≠ 0 ∨ ∃ i ∈ A, x.r i ≠ 0)

theorem run_eq (h : ZeroOracle z) (d : Order I) (A : Finset I) (x y : Symbol I K)
    (t : Finset I) (k : I) :
    let u := (x.mask t).diff y k
    (run z d A (mask d x t).value y k).Emits (u,test A u)
      (charge d [.dual A x y t k]) := by
  dsimp only
  rw [(mask_eq d x t).1]
  let u := x.mask t
  let c := -(u.r k / y.r k)
  have hq := quotient_eq h d (u.r k) (y.r k)
  have hr := micro_exact (Kernel.axpy K d.axis) (u.r,c,y.r)
  have hb := micro_exact (Kernel.active K d.axis) (A,u.f+c*y.f,(1 : K) • u.r + c • y.r)
  change (run z d A u y k).Emits (u.diff y k,test A (u.diff y k)) _
  simp only [run,Evaluation.Emits,hq.1,show -(u.r k / y.r k) = c from rfl,
    hr.1,hb.1,List.length_append,hq.2,hr.2,hb.2]
  constructor
  · simp only [test,Symbol.diff,one_mul,c]
  simp only [charge,bill,Part.ops,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Arms.Dag.Op.cost,List.length_cons,
    List.length_nil,Symbol.diff,one_mul,c,u]
  omega

end
end FastLDMI.Audit.StrictScalars.Dual
