import FastLDMI.Execution.Control.Transfer

/-! The two root scans share the same integer degree. Their calls use the actual intermediate target computed from the first return. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Control Format

def calibrate (r p : ℕ) : Calc ℕ :=
  let D := 12*r
  let a := coarseRun D (p+1) (p+1)
  let u := 8*(p+1)*(D*a.value+1)
  let c := coarseRun D u u
  ⟨2*c.value,
    [(.arithmetic,[12,r,D]),(.arithmetic,[p,1,p+1])] ++ transfer [D,p+1,p+1] ++ a.record ++
    [(.arithmetic,[8,p+1,8*(p+1)]),(.arithmetic,[D,a.value,D*a.value]),
      (.arithmetic,[D*a.value,1,D*a.value+1]),(.arithmetic,[8*(p+1),D*a.value+1,u])] ++
    transfer [D,u,u] ++ c.record ++ [(.arithmetic,[2,c.value,2*c.value])]⟩

theorem calibration_value (r p : ℕ) : (calibrate r p).value = scale r p := by
  simp only [calibrate,(coarse_agrees _ _ _).1]
  rfl

theorem calibration_cost (r p : ℕ) :
    (calibrate r p).record.length = 2*arith1+callWith 3+(initBase r p).cost+4*arith1+
      callWith 3+(nextBase r p).cost+arith1 := by
  simp only [calibrate,List.length_append,List.length_cons,List.length_nil,transfer_cost,
    (coarse_agrees _ _ _).2,(coarse_agrees _ _ _).1]
  rfl

end FastLDMI.Steps.Arithmetic
