import FastLDMI.Execution.Listing.Operand
import FastLDMI.Execution.Subcall.Margin

/-! # The current record and computed scalar operands of a margin operation -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Page
open Subcalls.Pages

inductive Arg (A B : Type) where
  | start (a : A) (width : ℕ)
  | expand (y : B) (next : ℕ)
  | commit (v : B) (s p : ℕ)

variable (w : Subcalls.Pages A B C) (R D s p : ℕ)

def read : Arg A B → CallTree.Payment
  | .start a n => ⟨_,w.start (a,n)⟩
  | .expand y n => ⟨_,w.expand (y,n)⟩
  | .commit v j k => ⟨_,w.finish (v,j,k)⟩

def initial (a : A × ℕ) : Script (Arg A B) :=
  basic [.load,.load] ++ numeric (width a.2) ++ basic [.store,.store,.jump] ++
  input (.start a.1 (width a.2).value) ++ basic [.store,.store,.store]

def attempt (y : B) : Script (Arg A B) :=
  let z := w.walk R s y
  basic [.load,.load] ++ numeric (increase R s) ++ basic [.store,.store,.jump] ++
    input (.expand y (increase R s).value) ++ basic [.load,.load,.load,.load,.load] ++
    numeric (decideNext R D p z.val.2) ++ basic [.branch]

def commit (v : B) : Script (Arg A B) :=
  basic [.load,.load,.load,.store,.store,.store,.jump] ++
    input (.commit v s p) ++ basic [.store]

def repeatStep : Script (Arg A B) := basic [.store,.store,.store,.jump]

theorem initial_eq (a : A × ℕ) : project (read w) (initial a) = w.openTape a := by
  simp only [initial,project_append,project_numeric,project_basic,project_input]
  rfl

theorem attempt_eq (y : B) :
    project (read w) (attempt w R D s p y) = w.checkTape R D s p y := by
  simp only [attempt,project_append,project_numeric,project_basic,project_input]
  rfl

theorem commit_eq (v : B) : project (read w) (commit s p v) = w.commitTape s p v := by
  simp only [commit,project_append,project_basic,project_input]
  rfl

theorem repeatStep_eq : project (read w) repeatStep = again := project_basic _ _

end Page

end
end FastLDMI.Listing
