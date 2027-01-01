import FastLDMI.Audit.RefundSession.Entry

/-! # Adding independent lifetimes

The stored order of lifetimes is trial order followed by layer order.
Within one lifetime the command order is exactly its execution order. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
open LDMI Finset Control Micro Arms.Dag Spool Flow Hardware
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 260000
set_option maxRecDepth 2800
set_option synthInstance.maxSize 2400

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

structure Account (X : Type) where
  tables : List (Lifetime X)
  other : ℕ

namespace Account

def empty (X : Type) (n : ℕ) : Account X := ⟨[],n⟩
def add (p r : Account X) : Account X := ⟨p.tables ++ r.tables,p.other+r.other⟩
def offset (p : Account X) (n : ℕ) : Account X := ⟨p.tables,p.other+n⟩

def work (p : Account X) (q : Room d) (s : Scratch X) :=
  p.other + (p.tables.map fun t => (t.events q s).length).sum

def expired (p : Account X) (q : Room d) :=
  (p.tables.map fun t => t.expired q).sum

def clock (p : Account X) (q : Room d) (s : Scratch X) :=
  p.work q s + p.expired q

theorem empty_clock (q : Room d) (s : Scratch X) (n : ℕ) :
    (empty X n).clock q s = n := rfl

theorem add_clock (p r : Account X) (q : Room d) (s : Scratch X) :
    (p.add r).clock q s = p.clock q s + r.clock q s := by
  simp only [clock,work,expired,add,List.map_append,List.sum_append]
  omega

theorem offset_clock (p : Account X) (q : Room d) (s : Scratch X) (n : ℕ) :
    (p.offset n).clock q s = p.clock q s + n := by
  simp only [clock,work,expired,offset]
  omega

theorem add_count (p r : Account X) :
    (p.add r).tables.length = p.tables.length + r.tables.length :=
  List.length_append

theorem offset_count (p : Account X) (n : ℕ) :
    (p.offset n).tables.length = p.tables.length := rfl

theorem empty_count (X : Type) (n : ℕ) : (empty X n).tables.length = 0 := rfl

end Account

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
