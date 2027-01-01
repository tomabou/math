import FastLDMI.CounterAudit.Totals
import FastLDMI.CounterAudit.Seek
import FastLDMI.CounterAudit.Travel
import FastLDMI.Window.Ruler.Spend

/-! Duration and width conversions along the common trial path. -/

namespace FastLDMI.CounterAudit
open LDMI Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U W R T I K A B : Type}

open Gliding

def twice (k : ℕ) : Evaluation ℤ :=
  ⟨2*(k : ℤ),[.load,.index,.literal,.arithmetic]⟩

theorem twice_ok (k : ℕ) : (twice k).Emits (2*(k : ℤ)) 4 := ⟨rfl,rfl⟩

variable [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  [Field K] [DecidableEq K]

def ferry (a : Axis T) (w : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (b : Numeric.Tree T W) (f : Tier.Install.Snapshot T I K) (t : Finset T) (F : Finset W)
    (u : ℤ) : Result (Epoch.Output (Axes T I) K) :=
  let m := Pulse.eval (Distance.Program.partners v K Unit) ()
  let g := Pulse.eval (Distance.Program.mark a w v K) (f.tree,b.pos,t,F)
  let r := Pulse.mask v (fun _ => Pulse.ref true)
  let j := Ferry.liftAll v f.tree t u
  let y := travel v β m.val f.bank.owner r.val g.val 0 u j.value
  ⟨y.value,m.time+g.time+r.time+j.cost+y.cost+80⟩

theorem ferry_ok (a : Axis T) (w : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (b : Numeric.Tree T W) (f : Tier.Install.Snapshot T I K) (t : Finset T) (F : Finset W)
    (u : ℤ) : ferry a w v β b f t F u = Ferry.launch a w v β b f t F u := by
  simp only [ferry,travel_ok]
  rfl

/-- Seven remaining argument references and two transfers around the
explicit doubling and signed half conversion. -/
def attempt (a : Axis T) (w : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (b : Numeric.Tree T W) (f : Tier.Install.Snapshot T I K) (t : Finset T) (F : Finset W)
    (k : ℕ) : Result ℕ :=
  let d := twice k
  let y := ferry a w v β b f t F d.value
  let z := half y.value.1
  ⟨z.value,y.cost+(7+d.events.length+2+z.events.length)⟩

theorem attempt_ok (a : Axis T) (w : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (b : Numeric.Tree T W) (f : Tier.Install.Snapshot T I K) (t : Finset T) (F : Finset W)
    (k : ℕ) : attempt a w v β b f t F k = Ruler.attempt a w v β b f t F k := by
  simp only [attempt,ferry_ok,(twice_ok _).1,(twice_ok _).2,(half_ok _).1,(half_ok _).2]
  rfl

def compute (w : Axis W) (i : Axis I) (a : Axis T) (v : Axis (Axes T I)) (β : MM.Bank)
    (b : Numeric.Tree T W) (f : Tier.Install.Snapshot T I K) (t : Finset T)
    (u : I → ℤ) (p : I → Scaling.Mark) (δ : T → ℤ) (F : Finset W)
    (q : W → Option ℕ) : Result (W → ℕ) :=
  let k := cap w i a F q u p δ
  let h : Evaluation ℕ := ⟨v.len+1,[.load,.literal,.arithmetic,.store]⟩
  let r := seek (attempt a w v β b f t F) k.value v.len h.value 1
  let y := Ruler.broadcast w F r.value
  ⟨y.val,k.cost+r.cost+y.time+(76+h.events.length)⟩

theorem compute_ok (w : Axis W) (i : Axis I) (a : Axis T) (v : Axis (Axes T I)) (β : MM.Bank)
    (b : Numeric.Tree T W) (f : Tier.Install.Snapshot T I K) (t : Finset T)
    (u : I → ℤ) (p : I → Scaling.Mark) (δ : T → ℤ) (F : Finset W) (q : W → Option ℕ) :
    compute w i a v β b f t u p δ F q = Ruler.compute w i a v β b f t u p δ F q := by
  have e := funext (attempt_ok a w v β b f t F)
  simp only [compute,cap_ok,seek_ok,e]
  rfl

end
end FastLDMI.CounterAudit
