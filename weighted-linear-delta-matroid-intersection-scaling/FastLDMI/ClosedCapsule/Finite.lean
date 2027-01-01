import FastLDMI.ClosedCapsule.Advance
import FastLDMI.WindowSteps.Compact

/-! Run the closed packets with the finite-site counter. The four operations of the descending counter occur in this implementation, not in the local update body. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq T] [DecidableEq I] [Field K]

variable {n : ℕ}

def visit (v : Axis (Axes T I)) (β : MM.Bank) (F : Finset (Fin n))
    (j : Jobs T I K (Fin n)) (w : Fin n) (x : Store (Axes T I) K) :
    MM.Result (Store (Axes T I) K) :=
  match (if w ∈ F then j w else none) with
  | none => ⟨x,8⟩
  | some p =>
    let q := attach v β p x
    ⟨q.value,q.cost+16⟩

theorem visit_eq (v : Axis (Axes T I)) (β : MM.Bank) (F : Finset (Fin n))
    (j : Jobs T I K (Fin n)) (w : Fin n) (x : Store (Axes T I) K) :
    let p := visit v β F j w x
    (⟨p.value,4+p.cost⟩ : MM.Result _) = WindowSteps.update v F (exposeAll β j) w x := by
  by_cases h : w ∈ F
  · simp only [visit,WindowSteps.update,h,↓reduceIte,exposeAll,attach_eq]
    cases j w with
    | none => rfl
    | some p =>
      apply congrArg₂ MM.Result.mk
      · rfl
      change 4 + ((Tiles.attach v (expose β p) x).cost + 16) = _ + 20
      omega
  simp only [visit,WindowSteps.update,h,↓reduceIte]

def down (v : Axis (Axes T I)) (β : MM.Bank) (F : Finset (Fin n))
    (j : Jobs T I K (Fin n)) :
    (k : ℕ) → k ≤ n → Store (Axes T I) K → MM.Result (Store (Axes T I) K)
  | 0,_,x => ⟨x,3⟩
  | k+1,h,x =>
    let i := WindowSteps.position k h
    let p := visit v β F j i.value x
    let t := down v β F j k (Nat.le_of_succ_le h) p.value
    ⟨t.value,i.cost+p.cost+t.cost⟩

theorem down_eq (v : Axis (Axes T I)) (β : MM.Bank) (F : Finset (Fin n))
    (j : Jobs T I K (Fin n)) (k : ℕ) (h : k ≤ n) (x : Store (Axes T I) K) :
    down v β F j k h x =
      WindowSteps.measured (WindowSteps.down v F (exposeAll β j) k h x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [down,WindowSteps.down,WindowSteps.measured_bind,WindowSteps.slot_eq,← visit_eq,ih]
    rfl

end
end FastLDMI.ClosedCapsule

/-! The finite instance of the actual service. It stores and executes only data packets. The logical conversion to function-valued packets is confined to the proof. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq T] [DecidableEq I] [Field K]

variable [DecidableEq K]

def onFin (n : ℕ) (c : Coefficients) (v : Axis (Axes T I)) (seed : T)
    (β : MM.Bank) (x : Global.Scene T I K (Fin n) × (Fin n → ℕ)) :
    MM.Result (Global.Moved T I K (Fin n)) :=
  let a := Axis.fin n c
  let y := x.1
  let b := book a v β y.tree y.grid y.live.snap.tree y.live.active y.chosen x.2
  let r := down v β y.chosen b.value n le_rfl y.live.snap.tree
  let d := Global.Sweep.doubled a v y.tree seed x.2 y.grid
  ⟨(r.value,d.val),b.cost+r.cost+d.time+100⟩

theorem onFin_eq (n : ℕ) (c : Coefficients) (v : Axis (Axes T I)) (seed : T)
    (β : MM.Bank) (x : Global.Scene T I K (Fin n) × (Fin n → ℕ)) :
    onFin n c v seed β x = Convoy.perform (Axis.fin n c) v seed β x := by
  rw [onFin,Convoy.perform,← book_eq,down_eq,WindowSteps.axis_eq (c:=c)]
  rfl

theorem advance_fin (n : ℕ) (c : Coefficients) (v : Axis (Axes T I)) (seed : T)
    (β : MM.Bank) :
    Stations.task (fun x : Global.Scene T I K (Fin n) × (Fin n → ℕ) =>
      Pulse.invoke (onFin n c v seed β x)) = Convoy.advance (.fin n c) v seed β := by
  simp only [onFin_eq]
  rfl

theorem checked (n : ℕ) (c : Coefficients) (v : Axis (Axes T I)) (seed : T)
    (β : MM.Bank) (x : Global.Scene T I K (Fin n) × (Fin n → ℕ)) :
    onFin n c v seed β x = WindowSteps.measured (WindowSteps.onFin n c v seed β x) := by
  rw [onFin_eq,WindowSteps.onFin_eq]

end
end FastLDMI.ClosedCapsule
