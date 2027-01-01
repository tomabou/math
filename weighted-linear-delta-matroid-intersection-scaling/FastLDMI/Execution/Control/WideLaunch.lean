import FastLDMI.Execution.Control.CalibrateBound
import FastLDMI.Execution.Control.Locate
import FastLDMI.Execution.Control.WidePowers
import FastLDMI.Blocking.Pipe.Tier.WideLaunch

/-! The wide launch computes the padded size, calibration, grid key and all twelve powers from their predecessors. The separate overhead accounts for fixed argument handling and assembly. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Tier.Wide Tier.Epoch.Schedule Control Format

def wideRun (y : Blueprint) (n G : ℕ) : Calc Slots :=
  let b := calibrate y.kit.depth (64*n-1)
  let j := locate b.value 6 7 y.steps G
  let x := widePowers (y.menu j.value) b.value y.steps j.value.val
  ⟨x.value,[(.arithmetic,[64,n,64*n]),(.arithmetic,[64*n,1,64*n-1])] ++ b.record ++
    j.record ++ x.record⟩

theorem wide_run_value (y : Blueprint) (n G : ℕ) :
    (wideRun y n G).value = (y.launch n G).value := by
  simp only [wideRun,(wide_exact _ _ _ _).1,calibration_value,locate_value,Blueprint.launch]
  rfl

theorem wide_run_cost (y : Blueprint) (n G : ℕ) :
    (wideRun y n G).record.length + 168 = (y.launch n G).cost := by
  simp only [wideRun,List.length_append,List.length_cons,List.length_nil,
    calibration_cost,locate_cost,locate_value,calibration_value]
  let b := scale y.kit.depth (64*n-1)
  let j := (Bank.seek (7*y.steps) (8*G) 1 (Bank.repeated b 6).value).value
  have h := (wide_exact (y.menu j) b y.steps j.val).2
  unfold j b at h
  rw [← Nat.add_assoc, Nat.add_assoc _ _ 168,show 168 = 148+20 by rfl,
    ← Nat.add_assoc _ 148 20,h]
  simp only [Blueprint.launch,scale,nextBase,target,initBase,fields,callWith,
    sendArgs,produce,returnArgs,fetch1,store1,pass1,arith1]
  omega

end FastLDMI.Steps.Arithmetic
