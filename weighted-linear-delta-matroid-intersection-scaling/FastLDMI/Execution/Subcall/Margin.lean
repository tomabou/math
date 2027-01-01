import FastLDMI.Execution.Subcall.Tape

/-! # Programs for initial opening, expansion, test and commit -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

/-- Only time-monad computations inhabit the three slots. -/
structure Pages (A B C : Type) where
  start : A × ℕ → Pulse (B × ℕ)
  expand : B × ℕ → Pulse (B × ℕ)
  finish : B × ℕ × ℕ → Pulse C

namespace Pages
open Margin
variable (w : Pages A B C) (R D s p q : ℕ)

def tasks : Margin.Tasks A B C :=
  ⟨Tier.Tail.graphOf w.start,Tier.Tail.graphOf w.expand,Tier.Tail.graphOf w.finish⟩

def width (n : ℕ) := Steps.runProg firstCode n

def increase := Steps.runProg stepCode (R,s)

def decideNext := Steps.runProg (testCode D) (R,p,q)

def boot (x : A × ℕ) := w.start (x.1,(width x.2).value)

def openTape (x : A × ℕ) : Tape :=
  units [.load,.load] ++ number (width x.2) ++ units [.store,.store,.jump] ++
  eval (w.boot x) ++ units [.store,.store,.store]

def walk (y : B) := w.expand (y,(increase R s).value)

def checkTape (y : B) : Tape :=
  let z := w.walk R s y
  units [.load,.load] ++ number (increase R s) ++ units [.store,.store,.jump] ++
    eval z ++ units [.load,.load,.load,.load,.load] ++
    number (decideNext R D p z.val.2) ++ units [.branch]

def flush (v : B) := w.finish (v,s,p)

def commitTape (v : B) : Tape :=
  units [.load,.load,.load,.store,.store,.store,.jump] ++ eval (w.flush s p v) ++ units [.store]

def again : Tape := units [.store,.store,.store,.jump]

theorem width_value (n : ℕ) : (width n).value = (first n).out :=
  value_num _ _

theorem increase_value : (increase R s).value = (step R s).out :=
  value_num _ _

theorem decide_value : (decideNext R D p q).value = (grow R D p q).out :=
  value_num _ _

theorem open_ticks (x : A × ℕ) :
    elapsed (w.openTape x) = initialCost x.2 + (w.boot x).time := by
  simp only [openTape,append,count_units,count_eval,width,count_num,initialCost,first,
    List.length_cons,List.length_nil]
  omega

theorem check_ticks (y : B) :
    elapsed (w.checkTape R D s p y) =
    checkCost R D s p (w.walk R s y).val.2 + (w.walk R s y).time := by
  simp only [checkTape,append,count_units,count_eval,increase,decideNext,count_num,
    checkCost,step,grow,List.length_cons,List.length_nil]
  omega

theorem again_ticks : elapsed again = moreCost := by rw [again,count_units];rfl

theorem commit_ticks (v : B) :
    elapsed (w.commitTape s p v) = lastCost + (w.flush s p v).time := by
  simp only [commitTape,append,count_units,count_eval,List.length_cons,List.length_nil,lastCost]
  omega

end Pages

end
end FastLDMI.Subcalls
