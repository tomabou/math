import FastLDMI.Audit.PrivateBatch.Log
import FastLDMI.Audit.CellOrigin.Current
import FastLDMI.Global.Marked.Attempt

/-! # Actual arguments to the physical exchange -/

open LDMI LDMI.Check Matrix
namespace FastLDMI.Audit.PrivateBatch
open Global Global.Marked Polar Numeric Numeric.Dynamic Arbor CellOrigin
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 2000
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]


structure Request (T I K : Type) where
  source : Store (Axes T I) K
  table : Square T I K
  oldMat : Mat (Axes T I) K
  live : Finset T
  before : Pay T I
  newMat : Mat (Axes T I) K
  terminals : Finset T
  pairs : Finset I
  after : Pay T I

abbrev Worker (T I K : Type) := Request T I K → Isolated.Trace (Marked.State T I K)

def original (h : Handler T I K) (z : Request T I K) : Pulse (Marked.State T I K) :=
  h.exchange z.source z.table z.oldMat z.live z.before z.newMat z.terminals z.pairs z.after

def discount (h : Handler T I K) (w : Worker T I K) (z : Request T I K) :=
  (original h z).time - (w z).time

def Sound (h : Handler T I K) (w : Worker T I K) :=
  ∀ z, Isolated.Fits (w z) (original h z)

def perform (w : Worker T I K) (v : Axis (Axes T I)) (b : Axis I) (α : I → ℤ)
    (L : Mat (Axes T I) K) (t : Finset T) (d : Finset I)
    (o : Instruction T I K) (x : Band T I K) := do
  let p ← paid (Marked.load b α x)
  let y ← paid (Pulse.fst p)
  let s ← paid (Pulse.snd p)
  let X ← paid (Pulse.fst s)
  let G ← paid (Pulse.snd s)
  let C ← paid (Pulse.ref y.chart)
  let A ← paid (Pulse.ref C.mat)
  let u ← paid (Pulse.ref C.live)
  let z ← paid (o y)
  let D ← paid (Pulse.ref z.chart)
  let k ← paid (pay v C)
  let m ← paid (pay v D)
  let a ← send w ⟨X,G,A,u,k,L,t,d,m⟩
  paid (writeBack x z a)

omit [Fintype T] [Fintype I] [DecidableEq T] [Field K] in
theorem performs {w : Worker T I K} {h : Handler T I K} (ok : Sound h w)
    (v : Axis (Axes T I)) (b : Axis I) (α : I → ℤ)
    (L : Mat (Axes T I) K) (t : Finset T) (d : Finset I)
    (o : Instruction T I K) (x : Band T I K) :
    Correct (discount h w) (perform w v b α L t d o x)
      (Marked.execute v b α (move h L t d) o x) := by
  unfold perform Marked.execute
  apply Correct.seq (kept _); intro p
  apply Correct.seq (kept _); intro y
  apply Correct.seq (kept _); intro s
  apply Correct.seq (kept _); intro X
  apply Correct.seq (kept _); intro G
  apply Correct.seq (kept _); intro C
  apply Correct.seq (kept _); intro A
  apply Correct.seq (kept _); intro u
  apply Correct.seq (kept _); intro z
  apply Correct.seq (kept _); intro D
  apply Correct.seq (kept _); intro k
  apply Correct.seq (kept _); intro m
  apply Correct.seq (sent w (original h) ⟨X,G,A,u,k,L,t,d,m⟩ (ok _))
  intro a
  exact kept _

variable [DecidableEq K]

/-- Keep the handle to the pivot in the local slot passed to the following worker.
The other two arguments of the fixed closure remain in scope. -/
def positive (w : Worker T I K) (c : Controller T I K) (α : I → ℤ)
    (x : Band T I K) (t : Finset T) (d : Finset I) := do
  let p ← paid (Pulse.snd x)
  let A ← paid (Pulse.snd p)
  let L ← paid (Marked.pivot c.axes c.kernel A t d)
  let B ← paid (Pulse.ref L)
  let o ← paid (Pulse.ref (change c.terminals c.pairs L t d))
  perform w c.axes c.pairs α B t d o x

omit [Fintype T] [Fintype I] in
theorem positive_correct {w : Worker T I K} {c : Controller T I K}
    (ok : Sound c.positive w) (α : I → ℤ) (x : Band T I K)
    (t : Finset T) (d : Finset I) :
    Correct (discount c.positive w) (positive w c α x t d)
      (Marked.positivePivot c α x t d) := by
  unfold positive Marked.positivePivot
  apply Correct.seq (kept _); intro p
  apply Correct.seq (kept _); intro A
  apply Correct.seq (kept _); intro L
  apply Correct.ref
  apply Correct.seq (kept _); intro o
  exact performs ok _ _ _ _ _ _ _ _


end
end FastLDMI.Audit.PrivateBatch
