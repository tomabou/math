import FastLDMI.ClosedCapsule.Block
import FastLDMI.ClosedCapsule.Packet

/-! Use the packet's box axis to execute the program. The box width and the batch width play distinct roles. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}

def small (p : Packet V K) : Store V K :=
  Recode.view p.box.into p.box.out p.answer.2.1

def attach (v : Axis V) (β : MM.Bank) (p : Packet V K) (z : Store V K) :
    MM.Result (Store V K) :=
  if h : 0 < p.box.n then
    let y := Cells.forest v p.area (small p)
    let r := weld v p.box.ax β h p.box.out p.box.into p.area z y.value p.answer.2.2
    ⟨r.value,y.cost+r.cost+60⟩
  else ⟨z,5⟩

theorem attach_eq (v : Axis V) (β : MM.Bank) (p : Packet V K) (z : Store V K) :
    attach v β p z = Tiles.attach v (expose β p) z := by
  simp only [attach,weld_eq]
  rfl

omit [DecidableEq V] in
theorem square_run (β : MM.Bank) (p : Packet V K)
    (X : Matrix (Fin p.box.n) (Fin p.box.n) K) :
    let a := p.answer.2.2
    agrees p.box.ax β a.pos (run p.box.ax β a.pos a.body X) ((expose β p).answer.2.2 X) :=
  run_eq ..

end
end FastLDMI.ClosedCapsule

/-! Process packets from the completed book, using the returned store at each update. The do-nothing and missing-site branches have no replay. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq T] [DecidableEq I] [DecidableEq W] [Field K]

def sequence (v : Axis (Axes T I)) (β : MM.Bank) (x : Store (Axes T I) K)
    (F : Finset W) (j : Jobs T I K W) : List W → MM.Result (Store (Axes T I) K)
  | [] => ⟨x,3⟩
  | w::l =>
    let z := sequence v β x F j l
    match (if w ∈ F then j w else none) with
    | none => ⟨z.value,z.cost+12⟩
    | some p =>
      let q := attach v β p z.value
      ⟨q.value,z.cost+q.cost+20⟩

theorem sequence_eq (v : Axis (Axes T I)) (β : MM.Bank) (x : Store (Axes T I) K)
    (F : Finset W) (j : Jobs T I K W) (l : List W) :
    sequence v β x F j l = Convoy.seq v x F (exposeAll β j) l := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [sequence,Convoy.seq,ih]
    by_cases h : w ∈ F
    · simp only [h,↓reduceIte,exposeAll,attach_eq]
      cases j w <;> rfl
    simp only [h,↓reduceIte]
    rfl

variable [DecidableEq K]

def perform (a : Axis W) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (x : Global.Scene T I K W × (W → ℕ)) : MM.Result (Global.Moved T I K W) :=
  let c := x.1
  let b := book a v β c.tree c.grid c.live.snap.tree c.live.active c.chosen x.2
  let r := sequence v β c.live.snap.tree c.chosen b.value a.indices
  let d := Global.Sweep.doubled a v c.tree seed x.2 c.grid
  ⟨(r.value,d.val),b.cost+r.cost+d.time+100⟩

theorem perform_eq (a : Axis W) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (x : Global.Scene T I K W × (W → ℕ)) :
    perform a v seed β x = Convoy.perform a v seed β x := by
  rw [perform,Convoy.perform,← book_eq,sequence_eq]
  rfl

theorem advance_eq (a : Axis W) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank) :
    Stations.task (fun x : Global.Scene T I K W × (W → ℕ) =>
      Pulse.invoke (perform a v seed β x)) = Convoy.advance a v seed β := by
  simp only [perform_eq]
  rfl

end
end FastLDMI.ClosedCapsule
