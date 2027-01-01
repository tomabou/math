import FastLDMI.GuardRows.Request
import FastLDMI.Window.Convoy.Advance

/-! Prepare every packet first, then consume the current ambient matrix in order. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

variable {T I W : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W] [Field K]

def sequence (v : Axis (Axes T I)) (x : Arbor.Store (Axes T I) K) (F : Finset W)
    (jobs : W → Option (Ship.Packet (Axes T I) K)) (old : W → ForestMemory v K) :
    List W → Result (Arbor.Store (Axes T I) K)
  | [] => ⟨x,3⟩
  | w::l =>
    let z := sequence v x F jobs old l
    let p := if w ∈ F then jobs w else none
    match p with
    | none => ⟨z.value,z.cost+12⟩
    | some o =>
      let a := attach v o.area o z.value (old w)
      ⟨a.value,z.cost+a.cost+20⟩

theorem sequence_eq (v : Axis (Axes T I)) (x : Arbor.Store (Axes T I) K)
    (F : Finset W) (jobs : W → Option (Ship.Packet (Axes T I) K))
    (old : W → ForestMemory v K) (l : List W) :
    sequence v x F jobs old l = Convoy.seq v x F jobs l := by
  letI := Fintype.ofList v.indices v.contains
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [sequence,Convoy.seq,ih]
    simp only [attach_eq,Tiles.attach]
    cases (if w ∈ F then jobs w else none) <;> rfl

variable [DecidableEq K]

def perform (w : Axis W) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (x : Global.Scene T I K W × (W → ℕ)) (a : W → LocalMemory K)
    (b : W → ForestMemory v K) : Result (Global.Moved T I K W) :=
  let c := x.1
  let s := book w v β c.tree c.grid c.live.snap.tree c.live.active c.chosen x.2 a
  let r := sequence v c.live.snap.tree c.chosen s.value b w.indices
  let d := Global.Sweep.doubled w v c.tree seed x.2 c.grid
  ⟨(r.value,d.val),s.cost+r.cost+d.time+100⟩

theorem perform_eq (w : Axis W) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (x : Global.Scene T I K W × (W → ℕ)) (a : W → LocalMemory K)
    (b : W → ForestMemory v K) :
    perform w v seed β x a b = Convoy.perform w v seed β x := by
  simp only [perform,book_eq,sequence_eq]
  rfl

def advance (w : Axis W) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (a : W → LocalMemory K) (b : W → ForestMemory v K) :
    Scaling.Task (Global.Scene T I K W × (W → ℕ)) (Global.Moved T I K W) :=
  Stations.task fun x => Pulse.invoke (perform w v seed β x a b)

theorem advance_eq (w : Axis W) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (a : W → LocalMemory K) (b : W → ForestMemory v K) :
    advance w v seed β a b = Convoy.advance w v seed β := by
  simp only [advance,perform_eq]
  rfl

end
end FastLDMI.GuardRows
