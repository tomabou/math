import FastLDMI.Execution.Subcall.Receipt
import FastLDMI.Execution.Boundary.Funded

/-! # All instruction sites use unit steps or time-monad expressions -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

/-- No service-call constructor or externally timed task. The first
three kinds cost one unit. The fourth gets its time from the monadic
computation that produced its value. -/
inductive Token where
  | outer (u : CallTree.Simple)
  | localStep (u : Boundary.UnitOp)
  | control (u : Steps.Event)
  | expr {A : Type} (q : Pulse A)

def Token.ticks : Token → ℕ
  | .outer _ | .localStep _ | .control _ => 1
  | .expr q => q.time

def Token.valTime : Token → Option CallTree.Payment
  | .expr q => some ⟨_,q⟩
  | _ => none

def Token.basic : Token → Bool
  | .expr _ => false
  | _ => true

def Token.external : Token → Option CallTree.Simple
  | .outer u => some u
  | _ => none

def token : Item → Token
  | .unit u => .control u
  | .expr q => .expr q

def clock (s : List Token) := (s.map Token.ticks).sum

theorem clock_append (a b : List Token) : clock (a ++ b) = clock a + clock b := by
  simp [clock]

theorem clock_map (l : Tape) : clock (l.map token) = elapsed l := by
  have h : Token.ticks ∘ token = Item.ticks := by funext v;cases v <;> rfl
  rw [clock,List.map_map,h]
  rfl

theorem external_map (l : Tape) : (l.map token).filterMap Token.external = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp only [List.map_cons,token,List.filterMap_cons,Token.external,ih]

def expressions (s : List Token) : List CallTree.Payment := s.filterMap Token.valTime

def directSteps (s : List Token) : List Token := s.filter Token.basic

def sumTimes (s : List Token) := ((expressions s).map (fun v => v.2.time)).sum

theorem split (s : List Token) :
    s.length = (directSteps s).length + (expressions s).length ∧
    clock s = (directSteps s).length + sumTimes s := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a s ih =>
    cases a <;>
      simp only [sumTimes,directSteps,expressions,clock,List.length_cons,List.filter_cons,
        List.filterMap_cons,List.map_cons,List.sum_cons,Token.ticks,Token.valTime,
        Token.basic,ite_true,Bool.false_eq_true,ite_false] at * <;> omega

end
end FastLDMI.Subcalls
