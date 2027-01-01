import FastLDMI.PressAudit.Seq
import FastLDMI.PressAudit.Column
import FastLDMI.Global.Press.Core

/-! Staging the key assignments and carrying out scalar column updates. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
variable [DecidableEq U] [DecidableEq W]

def write (p : U × K) (x : Column U W K) := do
  let i ← charge (Pulse.fst p)
  let v ← charge (Pulse.snd p)
  events (x.put i v)

theorem write_ok (p : U × K) (x : Column U W K) :
    denotes Column.view (write p x) = charge (Press.write p x.view) := by
  rw [write,Press.write]
  apply denotes_then
  intro i
  apply denotes_then
  exact x.put_ok i

def update (p : Press.Pairing U K) (x : Column U W K) := do
  let a ← charge (Pulse.fst p)
  let b ← charge (Pulse.snd p)
  let y ← write b x
  write a y

theorem update_ok (p : Press.Pairing U K) (x : Column U W K) :
    denotes Column.view (update p x) = charge (Press.update p x.view) := by
  rw [update,Press.update]
  apply denotes_then
  intro a
  apply denotes_then
  intro b
  exact denotes_bind (write_ok b x) (write_ok a)

variable [Field K]

/-- Read the old scalar before the first store, even for a repeated key. -/
def pairAt (D : Press.Layout V U) (η : V → K) (δ : Bool) (x : Column U W K)
    (y : V → K) (r : K) (i : V) := do
  let a ← charge (Pulse.read D.live i)
  let b ← charge (Pulse.read D.archive i)
  let α ← charge (Pulse.read η i)
  let z ← charge (Pulse.read y i)
  let t ← charge (Pulse.fmul α r)
  let z' ← charge (Pulse.fsub z t)
  let u ← branch δ (fun _ => events (x.read b)) (fun _ => charge (Pulse.ref z'))
  let v ← branch δ (fun _ => charge (Pulse.ref 0)) (fun _ => events (x.read a))
  let f ← charge (Pulse.join a u)
  let g ← charge (Pulse.join b v)
  charge (Pulse.join f g)

omit [DecidableEq U] [DecidableEq W] in
theorem pairAt_ok (D : Press.Layout V U) (η : V → K) (δ : Bool) (x : Column U W K)
    (y : V → K) (r : K) (i : V) :
    pairAt D η δ x y r i = charge (Press.pairAt D η δ x.view y r i) := by
  cases δ <;> rfl

def records (D : Press.Layout V U) (η : V → K) (δ : Bool) (x : Column U W K)
    (y : V → K) (r : K) (l : List V) :=
  roll l (pairAt D η δ x y r) [] (fun a b => charge (Pulse.cons a b))

omit [DecidableEq U] [DecidableEq W] in
theorem records_ok (D : Press.Layout V U) (η : V → K) (δ : Bool) (x : Column U W K)
    (y : V → K) (r : K) (l : List V) :
    records D η δ x y r l = charge (Press.records D η δ x.view y r l) := by
  rw [records,funext (pairAt_ok D η δ x y r)]
  exact roll_charge l _ [] Pulse.cons

/-- Stage all assignments before committing the result in this column. -/
def keep (D : Press.Layout V U) (η : V → K) (δ : Bool) (x : Column U W K)
    (y : V → K) (r : K) (l : List V) := do
  let u ← records D η δ x y r l
  roll u (fun i => charge (Pulse.ref i)) x update

theorem keep_ok (D : Press.Layout V U) (η : V → K) (δ : Bool) (x : Column U W K)
    (y : V → K) (r : K) (l : List V) :
    denotes Column.view (keep D η δ x y r l) =
      charge (Press.keep D η δ x.view y r l) := by
  rw [keep,Press.keep,records_ok]
  apply denotes_then
  intro u
  exact by_state u Pulse.ref x update Press.update update_ok

end
end FastLDMI.PressAudit
