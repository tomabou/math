import FastLDMI.Platter.Resolve
import FastLDMI.Audit.Harvest.Array

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

/-- A support invocation specifies the directory position, the selected
point, and the actual bitmap handed to the operation. Its implementation
is selected from a fixed directory, never from a time argument. -/
inductive Item (V : Type) where
  | step : Steps.Event → Item V
  | mark : V → V → (V → Bool) → Item V

abbrev Path (V : Type) := List (Item V)

def scalar (e : List Steps.Event) : Path V := e.map .step

abbrev Writers (V : Type) := V → Spoke.Writer V

def ticks (w : Writers V) : Item V → ℕ
  | .step _ => 1
  | .mark u i b => (w u i b).time

def units (w : Writers V) (l : Path V) : ℕ := (l.map (ticks w)).sum

structure Run (V A : Type) where
  value : A
  path : Path V

variable {A : Type}

def Exact (w : Writers V) (r : Run V A) (p : Pulse A) :=
  r.value = p.val ∧ units w r.path = p.time

def addresses (l : Path V) : List (V × V) :=
  l.filterMap (fun i => match i with
    | .step _ => none
    | .mark m p _ => some (m,p))

theorem units_append (w : Writers V) (p q : Path V) :
    units w (p ++ q) = units w p + units w q := by simp [units]

theorem units_scalar (w : Writers V) (e : List Steps.Event) :
    units w (scalar e) = e.length := by
  induction e with
  | nil => rfl
  | cons i l ih =>
    change 1 + units w (scalar l) = _
    rw [ih,List.length_cons,Nat.add_comm]

theorem addresses_append (p q : Path V) :
    addresses (p ++ q) = addresses p ++ addresses q := by simp [addresses]

theorem addresses_scalar (e : List Steps.Event) :
    addresses (scalar e : Path V) = [] := by
  induction e with
  | nil => rfl
  | cons _ _ ih => exact ih

end
end FastLDMI.Audit.QueryTrace
