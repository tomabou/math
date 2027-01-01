import FastLDMI.Execution.Headers.Copy
import FastLDMI.Global.Feed.Transfer

/-!
# Reuse the actual column count when applying and decoding a block

All three occurrences as sizes (including the guard for the empty case)
are obtained from the final cursor of the same write loop. No length
parameter is supplied by the caller.
-/

open LDMI
namespace FastLDMI.Global.Feed
open Delivery Pulse Pulse.Consecutive

noncomputable section
variable {V K : Type}

def columns (v : Axis V) {n : ℕ} (a : Filled (V → K) n) := do
  let _ ← ref a.size
  Pulse.flip (Redo.slots a.size) v (Matrix.of a.view)

def sizedArray (v : Axis V) (D : List (V → K)) :
    MM.Result (Matrix V (Fin D.length) K) :=
  resume D fun a =>
    cast (congrArg (fun j => MM.Result (Matrix V (Fin j) K)) a.agrees) (observe (columns v a))

theorem sizedArray_eq (v : Axis V) (D : List (V → K)) :
    sizedArray v D = observe (array v D) := by
  simp only [sizedArray,columns,array,resume_eq,observe,bind_val,bind_time]
  rfl

variable [DecidableEq V] [Field K] [DecidableEq K]

def sizedPass (T : MM.Seed) (v : Axis V) (M d : ℕ) (H : List Tag)
    (Y : Finset V) (l : Pack V K) (D : List (V → K)) :=
  resume D fun a =>
    observe (do
      let X ← columns v a
      let n ← ref a.size
      let s ← Pulse.lt 0 n
      let m ← Pulse.test s (fun _ => ref n) (fun _ => ref 1)
      let B ← applyBlock T v (Redo.slots a.size) M m d H l Y X
      decode v B)

theorem sizedPass_eq (T : MM.Seed) (v : Axis V) (M d : ℕ) (H : List Tag)
    (Y : Finset V) (l : Pack V K) (D : List (V → K)) :
    sizedPass T v M d H Y l D = observe (pass T v M d H Y l D) := by
  simp only [sizedPass,columns,pass,array,resume_eq,observe,bind_val,bind_time,Nat.add_assoc]

end
end FastLDMI.Global.Feed

