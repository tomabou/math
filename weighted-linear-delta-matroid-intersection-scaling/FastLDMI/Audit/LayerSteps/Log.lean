import FastLDMI.ClosedCapsule.Source

namespace FastLDMI.Audit.LayerSteps
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

/-- The fixed table of component calls. No continuation or input fee. -/
inductive Call (V K : Type) : Type → Type 1 where
  | finish : Bool → Queue.Tray V K → Call V K (Matrix V V K)
  | start : Matrix V V K → Matrix V V K → Call V K (Spool.Twin V K)
  | schedule : (V → Option V) → Foil.Plate V K → Finset V → Call V K (List V)
  | shift : Stride.Board V K → Call V K (Stride.Board V K)
  | fall : Stride.Board V K → V → V → ℤ → (V → K) → Store V K →
      Call V K (Stride.Board V K × Stride.Slip V)
  | rejoin : Stride.Board V K → List V → Stride.Slip V → Call V K (Stride.Board V K × List V)
  | external : (V → V) → Matrix V V K → Call V K (Matrix V V K)
  | load : Store V K → Call V K (Stride.Board V K)

inductive Instruction (V K : Type) : Type 1 where
  | step : Steps.Event → Instruction V K
  | call {A : Type} : Call V K A → Instruction V K

abbrev Log (V K : Type) := List (Instruction V K)

structure Trace (V K A : Type) where
  value : A
  log : Log V K

variable {V K A : Type} [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

def basic (l : List Steps.Event) : Log V K := l.map .step

variable (v : Axis V) (β : MM.Bank) (h : 0 < b)

def perform : {A : Type} → Call V K A → MM.Result A
  | _, .finish c z => Queue.Tray.finish v β h c z
  | _, .start B X => Spool.Twin.start v B X
  | _, .schedule owner p E => Layering.schedule v owner p E
  | _, .shift t => Layering.shift v β h t
  | _, .fall t i r l f a => Stride.fall v t i r l f a
  | _, .rejoin t order p => Stride.rejoin v t order p
  | _, .external m X =>
    let z := Layering.Tables.external v m X
    ⟨z.val,z.time⟩
  | _, .load x => Layering.load v x

def ticks : Instruction V K → ℕ
  | .step _ => 1
  | .call a => (perform v β h a).cost

def units (l : Log V K) := (l.map (ticks v β h)).sum

def measured (q : Trace V K A) : MM.Result A :=
  ⟨q.value,units v β h q.log⟩

def Exact (q : Trace V K A) (z : MM.Result A) : Prop :=
  q.value = z.value ∧ units v β h q.log = z.cost

theorem Exact.eq {q : Trace V K A} {z : MM.Result A} (e : Exact v β h q z) :
    measured v β h q = z := by
  cases z
  exact congrArg₂ MM.Result.mk e.1 e.2

theorem units_append (l r : Log V K) :
    units v β h (l ++ r) = units v β h l + units v β h r := by
  rw [units,List.map_append,List.sum_append]
  rfl

theorem units_basic (z : List Steps.Event) :
    units (K:=K) v β h (basic z) = z.length := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    change units v β h ([.step a] ++ basic z : Log V K) = _
    change _ = z.length + 1
    rw [units_append,ih,Nat.add_comm]
    rfl

theorem units_call (p : Call V K A) :
    units v β h [.call p] = (perform v β h p).cost :=
  Nat.add_zero _

end
end FastLDMI.Audit.LayerSteps
