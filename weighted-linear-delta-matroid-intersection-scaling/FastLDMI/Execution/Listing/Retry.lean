import FastLDMI.Execution.Listing.Respond
import FastLDMI.Execution.Subcall.Trial

/-! # The doubling control executes before and after the correctly addressed calls -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Demand
open Subcalls.Trial
variable (w : Subcalls.Session A U V X) (d : Data (Fin n) I) (q : Cap) (g : ℕ)

def startOps : Script (Arg A U V X) := basic [.literal,.literal,.store,.store]

def one (l : Script (Arg A U V X)) : Script (Arg A U V X) :=
  (basic [.load,.load,.load,.load,.load,.load] ++ numeric (header d q) ++
    basic [.store,.store,.store,.store,.jump]) ++ l ++
  (basic [.load,.load] ++ numeric (success g) ++ basic [.branch])

def failOps : Script (Arg A U V X) :=
  numeric (change d q g) ++ basic [.store,.store,.store,.jump]

def successOps : Script (Arg A U V X) := basic [.store]

theorem one_eq (l : Script (Arg A U V X)) :
    project (read w) (one d q g l) = round d q (project (read w) l) g := by
  simp only [one,project_append,project_basic,project_numeric]
  rfl

theorem failOps_eq : project (read w) (failOps d q g) = retry d q g := by
  rw [failOps,project_append,project_numeric,project_basic]
  rfl

theorem startOps_eq : project (read w) startOps = setup := project_basic _ _
theorem successOps_eq : project (read w) successOps = endTape := project_basic _ _

inductive Batch : A → Cap → A → Script (Arg A U V X) → Prop
  | done {x q y g l}
      (go : Answered w (x,(header d q).value) (y,g) l) (ok : (success g).value = true) :
      Batch x q y (one d q g l)
  | more {x q v g l} {u : Cap} {y k}
      (go : Answered w (x,(header d q).value) (v,g) l) (yes : (success g).value = false)
      (shift : (change d q g).value = (u.root,u.odd)) (tail : Batch v u y k) :
      Batch x q y (one d q g l ++ failOps d q g ++ k)

end Demand

end
end FastLDMI.Listing
