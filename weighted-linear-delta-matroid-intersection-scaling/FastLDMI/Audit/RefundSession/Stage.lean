import FastLDMI.Audit.RefundSession.Attach

/-! # One independent observation stream per layer of the hardware -/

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
variable {I K D P Q : Type} [LinearOrder I] [Field K] [Fintype X]
  {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
  {r : Rig I K D α} {child : Rig I K D β} {tag : Receipt I K D β.Wire}

/-- A monitor for each chip, indexed by the actual rig. -/
def Watch (q : Room d) :
    {P : Type} → {α : Cable I P} → Rig I K D α → Type
  | _,_,.finish => Unit
  | _,_,.layer a _ b => Monitor q a × Watch q b

/-- Each call to a layer contributes commands to just its own list.
The counter at the bottom accounts for work at the terminal. -/
def Tapes (X : Type) :
    {P : Type} → {α : Cable I P} → Rig I K D α → Type
  | _,_,.finish => ℕ
  | _,_,.layer _ _ b => Batch X × Tapes X b

def ready :
    {P : Type} → {α : Cable I P} → (r : Rig I K D α) → Watch q r → r.State → Prop
  | _,_,.finish,_,_ => True
  | _,_,.layer _ _ b,w,s => w.1.ready s.1 ∧ ready b w.2 s.2

def startup :
    {P : Type} → {α : Cable I P} → (r : Rig I K D α) → Watch q r → ℕ
  | _,_,.finish,_ => 0
  | _,_,.layer _ _ b,w => w.1.fee + startup b w.2

def count :
    {P : Type} → {α : Cable I P} → (r : Rig I K D α) → Watch q r → ℕ
  | _,_,.finish,_ => 0
  | _,_,.layer _ _ b,w => w.1.count + count b w.2

def collect :
    {P : Type} → {α : Cable I P} → (r : Rig I K D α) → Watch q r → Tapes X r → Account X
  | _,_,.finish,_,n => .empty X n
  | _,_,.layer _ _ b,w,t => (w.1.collect t.1).add (collect b w.2 t.2)

/-- Consecutive segments of the same layer are concatenated in execution order. -/
def append :
    {P : Type} → {α : Cable I P} → (r : Rig I K D α) → Tapes X r → Tapes X r → Tapes X r
  | _,_,.finish,t,u => Nat.add t u
  | _,_,.layer _ _ b,t,u => (t.1.join u.1,append b t.2 u.2)

def idle (X : Type) :
    {P : Type} → {α : Cable I P} → (r : Rig I K D α) → ℕ → Tapes X r
  | _,_,.finish,n => n
  | _,_,.layer _ _ b,n => (.idle X n,idle X b 0)

def Paid :
    {P : Type} → {α : Cable I P} → (r : Rig I K D α) → Watch q r →
    Tapes X r → r.State → r.State → ℕ → Prop
  | _,_,.finish,_,n,_,_,c => n = c
  | _,_,.layer _ _ b,w,t,x,y,c =>
    ∃ m n, w.1.paid t.1 x.1 y.1 m ∧ Paid b w.2 t.2 x.2 y.2 n ∧ c = m+n

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
