import FastLDMI.CounterAudit.Prepare
import FastLDMI.Arms.DNS.Query
import FastLDMI.Execution.Steps.Events

/-! Pass the remaining count to the right child. Return a newly measured row. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

abbrev Answer (V : Type) := Measured (Tree V × Sized V)

def out (x : Seg V × List V) := (encode x.1,view x.2)

def standby (s : Tree V) (t : ℕ) : Answer V :=
  ⟨(s,⟨[],0⟩),t+11⟩

theorem standby_ok (s : Seg V) (t : ℕ) :
    standby (encode s) t = observe out (Seg.standby s t) := rfl

variable [DecidableEq V]

def record (c : Table V) (i j : V) (m : ℕ) : Measured (Table V) :=
  if m = 0 then
    let z := fuse c i j
    ⟨z.result,z.time+5⟩
  else ⟨c,4⟩

theorem record_ok (c : Cells V) (i j : V) (m : ℕ) :
    record (pack c) i j m = observe pack (Seg.record c i j m) := by
  simp only [record,Seg.record,fuse_ok]
  split <;> rfl

def left (b used : ℕ) : Steps.Evaluation ℕ :=
  let d := if used ≤ b then b-used else 0
  ⟨d,[.load,.load,.compare,.branch,.arithmetic]⟩

theorem left_ok (b used : ℕ) : (left b used).Emits (b-used) 5 := by
  refine ⟨?_,rfl⟩
  dsimp only [left]
  split <;> omega

/-- The five counter events belong to the 48 steps of Seg.overhead.
The input list and remaining count are passed by reference and register. -/
def finish (m : ℕ) (c : Table V) (f : V → Option V) (i j : V)
    (a z : Answer V) (p : Measured Bool) (k : Steps.Evaluation ℕ) : Answer V :=
  let u := paste z.result.2 a.result.2.data
  let w := record c i j u.result.size
  ⟨(.fork m w.result f a.result.1 z.result.1,u.result),
    p.time+a.time+z.time+u.time+w.time+(43+k.events.length)⟩

theorem finish_ok (m : ℕ) (c : Cells V) (f : V → Option V) (i j : V)
    (a z : Seg.Reply V) (p : Measured Bool) (b n : ℕ) :
    finish m (pack c) f i j (observe out a) (observe out z) p (left b n) =
      observe out (Seg.finish m c f i j a z p.time) := by
  simp only [finish,observe,out,(left_ok b n).2]
  simp only [record_ok,paste_ok]
  rfl

end Sizes
end
end FastLDMI.CounterAudit
