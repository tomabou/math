import FastLDMI.PressAudit.Normalize
import FastLDMI.PressAudit.Gives
import FastLDMI.Global.Press.Fast

/-! Direct replacement of the sparse row callback issued by Press.fast. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder

def option (x : Option A) (noneCase : Unit → Count B) (someCase : A → Count B) := do
  let o ← events (⟨x,[.load,.tag]⟩ : Evaluation (Option A))
  match o with
  | none => noneCase ()
  | some y => someCase y

variable [Field K]

def gather (P : Press.Sparse V K) (x : V → K) (z : Input V K) (i : V) := do
  let a ← charge (Pulse.read P i)
  option a (fun _ => do
    let y ← charge (Pulse.fst z)
    charge (Pulse.read y i)) fun l => do
      let u ← events (openRow z)
      let b ← sparse l u i
      let t ← charge (Pulse.read x i)
      charge (Pulse.fadd t b)

theorem gather_ok (P : Press.Sparse V K) (x : V → K) (z : Input V K) (i : V) :
    gather P x z i = charge (Press.gather P x (signal z) i) := by
  change denotes id (gather P x z i) = _
  simp only [gather,sparse_ok]
  rw [Press.gather]
  apply denotes_then
  intro b
  cases b <;> rfl

def column (P : Press.Sparse V K) (x : V → K) (z : Input V K)
    (η : V → K) (r : K) (i : V) := do
  let b ← gather P x z i
  let t ← charge (Pulse.read η i)
  let w ← charge (Pulse.fmul t r)
  charge (Pulse.fsub b w)

theorem column_ok (P : Press.Sparse V K) (x : V → K) (z : Input V K)
    (η : V → K) (r : K) (i : V) :
    column P x z η r i = charge (Press.column P x (signal z) η r i) := by
  rw [column,gather_ok]
  rfl

variable [DecidableEq V] [DecidableEq H] [DecidableEq K]

def applyRows (v : Axis V) (k : V) (c : Program V H K) (P : Press.Sparse V K)
    (η x : V → K) := do
  let f ← charge (Pulse.ref c)
  let u ← direct f x
  let y ← charge (Pulse.fst u)
  let r ← charge (Pulse.read y k)
  tab v (column P x u η r)

theorem applyRows_ok (v : Axis V) (k : V) {c : Program V H K} {m : Heavy.Machine V K}
    (h : Operates c m) (P : Press.Sparse V K) (η x : V → K) :
    applyRows v k c P η x = charge (Press.run v k m P η x) := by
  change denotes id (applyRows v k c P η x) = _
  rw [applyRows,Press.run]
  apply local_ref
  apply denotes_bind (direct_ok h x)
  intro u
  simp only [funext (column_ok P x u η _)]
  rfl

def fast (v : Axis V) (k : V) (s : Slots V) (q : V → ℤ) (l : ℤ)
    (m : Heavy.Machine V K) (c : Program V H K) (g : V → K) := do
  let P ← charge (Press.compileRows v s q m)
  let η ← normalize v k c m l g
  charge (Pulse.ref (applyRows v k c P η))

theorem fast_ok (v : Axis V) (k : V) (s : Slots V) (q : V → ℤ) (l : ℤ)
    {m : Heavy.Machine V K} {c : Program V H K} (h : Operates c m) (g : V → K) :
    Gives (fun op x => charge (op x))
      (fast v k s q l m c g) (Press.fast v k s q l m g) := by
  simp only [fast,normalize_ok v k h,Press.fast]
  apply Gives.same
  intro P
  apply Gives.same
  intro η
  exact ⟨funext (applyRows_ok v k h P η),rfl⟩

end
end FastLDMI.PressAudit
