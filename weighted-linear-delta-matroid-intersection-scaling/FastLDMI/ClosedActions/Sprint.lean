import FastLDMI.ClosedActions.Call
import FastLDMI.Global.Sprint.Run

/-! Reorientation uses the stored pair of edit histories. Both passes execute the same data with different input matrices. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}
variable [DecidableEq K]

def act (v : Axis V) (β : MM.Bank) (a : Orient V K) (X : Square V K) :=
  next (passSide v β (by decide : 0 < 2) a X) fun R =>
  chain (Pulse.flip v v R) fun T =>
  next (passSide v β (by decide : 0 < 2) a T) fun Y =>
  bill (Pulse.flip v v Y)

omit [DecidableEq K] in
theorem act_eq (v : Axis V) (β : MM.Bank) (a : Orient V K) (X : Square V K) :
    act v β a X = bill (Global.Sprint.act v (orient v β (by decide : 0 < 2) a) X) := by
  simp only [act,passSide_eq]
  rfl

def reorient (v : Axis V) (β : MM.Bank) (x : Store V K) : Pulse (View V K) := do
  let o ← Global.Sprint.owners v
  let s ← Global.Sprint.allMask v
  let d ← Pulse.ref 2
  Pulse.invoke (direction v β (by decide : 0 < 2) o s d x)

theorem reorient_eq (v : Axis V) (β : MM.Bank) (x : Store V K) :
    interpret (view v β (by decide : 0 < 2)) (bill (reorient v β x)) =
      bill (Global.Sprint.reorient v β x) := by
  simp only [reorient,Global.Sprint.reorient,← direction_eq]
  rfl

def finish (v : Axis V) (β : MM.Bank) (G : Square V K) (r : View V K) :=
  chain (Pulse.ref r.tree) fun y =>
  chain (Pulse.ref r.code) fun t =>
  next (act v β t G) fun Y =>
  bill (Pulse.join y Y)

omit [DecidableEq K] in
theorem finish_eq (v : Axis V) (β : MM.Bank) (G : Square V K) (r : View V K) :
    finish v β G r = bill (do
      let y ← Pulse.ref r.tree
      let t ← Pulse.ref (orient v β (by decide : 0 < 2) r.code)
      let Y ← Global.Sprint.act v t G
      Pulse.join y Y) := by
  simp only [finish,act_eq]
  rfl

end
end FastLDMI.ClosedActions

/-! The exact pulse returned to a sprint. A reorientation produces data and the interpreter runs that data twice. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}
variable [DecidableEq K]

def retouch (v : Axis V) (β : MM.Bank) (z : Global.Sprint.Pair V K) :
    Pulse (Global.Sprint.Pair V K) :=
  enter (Pulse.fst z) fun x =>
  chain (Pulse.snd z) fun G =>
  next (bill (reorient v β x)) (finish v β G)

theorem retouch_eq (v : Axis V) (β : MM.Bank) (z : Global.Sprint.Pair V K) :
    retouch v β z = Global.Sprint.retouch v β z := by
  apply bill_injective
  unfold retouch Global.Sprint.retouch
  apply enter_eq
  intro x
  apply chain_eq
  intro G
  apply next_eq (view v β (by decide : 0 < 2))
  · exact reorient_eq ..
  intro r
  exact finish_eq ..

end
end FastLDMI.ClosedActions

/-! Apply the equality at the output of the actual two microcode rounds. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq T] [DecidableEq I] [DecidableEq W] [Field K] [DecidableEq K]

variable [Fintype T] [Fintype I]

def sprint (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Global.Sprint.Work T I K W) := do
  let y ← Pulse.eval (Global.Sprint.runTwo t a v K) x
  retouch v β y

theorem sprint_eq (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Global.Sprint.Work T I K W) :
    sprint t a v β x = Global.Sprint.run t a v β x := by
  unfold sprint Global.Sprint.run
  simp only [retouch_eq]

end
end FastLDMI.ClosedActions
