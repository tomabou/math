import FastLDMI.Execution.Subcall.Tape

/-! # Executing the doubling controls from stored scalar operands -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Trial
open Doubling
variable (d : Data (Fin n) I) (q : Cap) (g : ℕ)

def header := Steps.runProg Doubling.code (d.M,d.ceiling,q.root,q.odd)

def success := Steps.runProg guardCode g

/-- The second input of the change program is the first result of
the header. The cap need not be recomputed. -/
def change := Steps.runProg changeCode (g,(header d q).value.1,q.root,q.odd)

def setup : Tape :=
  units [.literal,.literal,.store,.store]

def before : Tape :=
  units [.load,.load,.load,.load,.load,.load] ++ number (header d q) ++
    units [.store,.store,.store,.store,.jump]

def after : Tape :=
  units [.load,.load] ++ number (success g) ++ units [.branch]

def retry : Tape :=
  number (change d q g) ++ units [.store,.store,.store,.jump]

def endTape : Tape := units [.store]

theorem header_value : (header d q).value = (Doubling.header d q).out := value_num _ _

theorem success_value : (success g).value = decide (g = 0) :=
  (Steps.prog_exact guardCode g).1

theorem change_eq : change d q g = Steps.runProg changeCode (g,q.goal,q.root,q.odd) := by
  rw [change,header_value,Doubling.header_value]

theorem change_value : (change d q g).value =
    ((Chart.afterCap q g).root,(Chart.afterCap q g).odd) := by
  rw [change_eq,value_num]
  exact Doubling.next_value q g

theorem before_after : elapsed (before d q) + elapsed (after g) = Doubling.overhead d q g := by
  simp only [before,after,append,count_units,List.length_cons,List.length_nil,header,success,
    Doubling.header,count_num,Doubling.overhead,Dispatch.eval]
  omega

theorem retry_ticks : elapsed (retry d q g) = Doubling.advance q g := by
  rw [retry,append,count_units,change_eq,count_num]
  simp only [Doubling.advance,Doubling.next,List.length_cons,List.length_nil]

theorem begin_ticks : elapsed setup = 4 := by rw [setup,count_units];rfl
theorem end_ticks : elapsed endTape = 1 := by rw [endTape,count_units];rfl

end Trial

end
end FastLDMI.Subcalls
