import FastLDMI.Audit.CallTree.Loop

/-! # One computed window, followed by reset and an optional observation -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


variable (E)

/-- Both the selected window and the charge use these two executions.
The size and threshold data are passed to the classifier alongside the
actual live count. The final two writes form the retained window. -/
def enter (x : Node t m X) : Steps.Evaluation Window :=
  let n := count E x
  let k := classify E n.value
  ⟨⟨n.value,k.value⟩,[.load] ++ n.events ++ reads 5 ++ writes 6 ++ k.events ++
    [.store,.store,.tag,.branch]⟩

theorem enter_out (x : Node t m X) : (enter E x).value = E.window x := window_eq E x

theorem enter_time (x : Node t m X) :
    tally (operations E (enter E x)) =
      Clock.value (E.count x) + Clock.value (E.classify (E.count x).out) +
        Clock.fields 6 8 1 := by
  rw [tally_operations,←classify_eq,←count_eq]
  apply clock_eq <;>
    simp [Steps.Evaluation.numberValue,enter,Clock.value,Clock.fields,reads,writes]
  omega

inductive Opening : Arrows E where
  | plain {x u p} (low : (enter E x).value.zone.high = false)
      (reset : E.call x .reset u p) :
      Opening x ⟨x.tree,u⟩ (operations E (enter E x) ++ issue reset)
  | marked {x u p v q} (high : (enter E x).value.zone.high = true)
      (reset : E.call x .reset u p) (watch : E.call ⟨x.tree,u⟩ .watch v q) :
      Opening x ⟨x.tree,v⟩ (operations E (enter E x) ++ issue reset ++ issue watch)

variable {E}

theorem reset_time {v : X} {p : ℕ} (h : E.call x .reset v p) :
    tally (operations E (enter E x) ++ issue h) = E.header x p := by
  rw [tally_append,enter_time,tally_issue]
  rfl

theorem Opening.exists (h : E.Opening x y a) :
    ∃ l, Opening E x y l ∧ tally l = a := by
  cases h with
  | plain low p =>
    rw [←enter_out] at low
    exact ⟨_,.plain low p,reset_time p⟩
  | marked high p q =>
    rw [←enter_out] at high
    exact ⟨_,.marked high p q,by rw [tally_append,reset_time,tally_issue]⟩

theorem Opening.erase (h : Opening E x y i) : E.Opening x y (tally i) := by
  cases h with
  | plain low p =>
    rw [enter_out] at low
    rw [reset_time]
    exact .plain low p
  | marked high p q =>
    rw [enter_out] at high
    rw [tally_append,reset_time,tally_issue]
    exact .marked high p q

theorem Opening.unique (det : Deterministic E.op) (h : Opening E x y i)
    (g : Opening E x v j) : y = v ∧ i = j := by
  cases h with
  | plain low p =>
    cases g with
    | plain _ q =>
      obtain ⟨rfl,rfl⟩ := det p q
      exact ⟨rfl,rfl⟩
    | marked high => simp [low] at high
  | marked high p q =>
    cases g with
    | plain low => simp [low] at high
    | marked _ r s =>
      obtain ⟨rfl,rfl⟩ := det p r
      obtain ⟨rfl,rfl⟩ := det q s
      exact ⟨rfl,rfl⟩

end FastLDMI.CallTree
