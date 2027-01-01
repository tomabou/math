import FastLDMI.PressAudit.Evaluate

/-! The actual overwrite pass can start from the just-updated matrix. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
variable [DecidableEq U]

/-- Interpretation of the output directory. The first reference
denotes the current matrix at column `j`. The second is the pointer
returned by the circuit. -/
def entry (Y : Matrix U W K) (u : W → Head K) (j : W) :=
  (Column.mk Y j,u j)

/-- Read all entries in the row before replacing its directory slot. -/
def writeAt (w : Axis W) (u : W → Head K) (i : U) (Y : Matrix U W K) := do
  let x ← tab w (fun j => do
    let r ← charge (Pulse.read (entry Y u) j)
    let z ← charge (Pulse.fst r)
    events (z.read i))
  let A ← charge (Pulse.put (A := W → K) Y i x)
  charge (Pulse.ref (Matrix.of A))

theorem writeAt_val (w : Axis W) (u : W → Head K) (i : U) (Y : Matrix U W K) :
    (writeAt w u i Y).value = Y := by
  change Matrix.of (Function.update (β := fun _ => W → K) Y i (Y i)) = _
  rw [Function.update_eq_self]
  rfl

theorem writeAt_time (w : Axis W) (u : W → Head K) (i : U) (Y : Matrix U W K)
    (q : W → Heavy.Signal U K) (X : Matrix U W K) :
    (writeAt w u i Y).cost = (Delivery.writeAt w q i X).time := rfl

def replay (w : Axis W) (u : W → Head K) (l : List U) (Y : Matrix U W K) :=
  roll l (fun i => charge (Pulse.ref i)) Y (writeAt w u)

theorem replay_ok (w : Axis W) (u : W → Head K) (l : List U) (Y : Matrix U W K)
    (q : W → Heavy.Signal U K) (X : Matrix U W K) :
    (replay w u l Y).value = Y ∧ (replay w u l Y).cost =
      (Pulse.roll l Pulse.ref X (Delivery.writeAt w q)).time := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    let z := replay w u l Y
    let t := Pulse.roll l Pulse.ref X (Delivery.writeAt w q)
    rw [replay,roll,Pulse.roll]
    change (writeAt w u i z.value).value = Y ∧
      4+1+1+z.cost+1+(writeAt w u i z.value).cost =
      4+1+1+t.time+1+(Delivery.writeAt w q i t.val).time
    refine ⟨(writeAt_val ..).trans ih.1,?_⟩
    exact congrArg₂ Nat.add (congrArg (fun n => 4+1+1+n+1) ih.2) (writeAt_time ..)

def fill (w : Axis W) (u : W → Head K) (s : Delivery.Stage U K) (Y : Matrix U W K) := do
  let l ← charge (Pulse.ref s.keys)
  replay w u l Y

def Supported (s : Delivery.Stage U K) :=
  ∀ (x : U → K) i, i ∉ s.keys → (s.core x).val.1 i = x i

theorem fill_ok [Fintype U] [Fintype W] [DecidableEq W] [Field K] [DecidableEq K] (w : Axis W) (u : W → Head K)
    {s : Delivery.Stage U K} {p : Pass U W K} (h : Local p s.core)
    (e : Supported s) (X : Matrix U W K) :
    let Y := (evaluate w p X).matrix
    let t := (Delivery.evaluate w s X).val
    denotes id (fill w u s Y) = charge (Delivery.fill w s t X) := by
  let z := evaluate w p X
  let t := (Delivery.evaluate w s X).val
  have g := replay_ok w u s.keys z.matrix t X
  apply (denotes_iff ..).mpr
  refine ⟨g.1.trans ?_,congrArg (2+·) g.2⟩
  ext i j
  rw [Delivery.fill_at]
  have a : z.matrixᵀ j = (t j).1 := ((evaluated w h X).2 j).1
  change z.matrixᵀ j i = if i ∈ s.keys then (t j).1 i else X i j
  rw [a]
  split
  · rfl
  next n => exact e (Xᵀ j) i n

end
end FastLDMI.PressAudit
