import FastLDMI.Execution.Rows.Keys
import FastLDMI.Execution.Rows.Load
import FastLDMI.Global.Passage.Read

/-! # Read each packed entry and retain the requested rows -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V}

def withdraw (r : Cells v W K) (S : List (Key v W K)) : Pulse (Delivery.Pack W K) :=
  roll S (fun b => do
    let h ← ref b.val.hub
    let n ← ref (slot b)
    get r h n) [] (fun y z =>
      Pulse.cases y (fun _ => ref z) fun t => do
        let m ← ref t.pair
        Pulse.cases m (fun _ => ref z) fun s => do
          let u ← Pulse.snd s
          Pulse.cons u z)

/-- Erasing type annotations leaves the whole pulse unchanged. -/
theorem roll_erase {A B C D : Type} (e : A → B) (p : A → Pulse C) (q : B → Pulse C)
    (u : ∀ b, p b = q (e b)) (s : List A) (z : D) (join : C → D → Pulse D) :
    roll s p z join = roll (s.map e) q z join := by
  induction s with
  | nil => rfl
  | cons _ _ h => rw [List.map_cons,roll,roll,u,h]

theorem withdraw_eq (r : Register V W K) (S : List (Key v W K)) :
    withdraw (limit v r) S = Global.Passage.withdraw r (S.map Subtype.val) := by
  unfold withdraw Global.Passage.withdraw
  apply roll_erase
  intro b
  rfl

end
end FastLDMI.Global.Slate.Rows

