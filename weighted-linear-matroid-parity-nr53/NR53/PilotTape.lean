import NR53.RelayBooked
import NR53.RelayBoundary
import NR53.HeldWeight

/-! The reference board history is a projection of the combined execution. The auxiliary read-only client serves only to reuse theorems for arbitrary legal streams of board commands. It is absent from the machine input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Pilot
open Finset
variable {F X S : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j b r s t w c l : ℕ} {δ : ℝ}
  {p : Relay.Scan F}

section

abbrev Commands (F : Type) := Mem (Held.Online.Command F)
abbrev Tape (F : Type) := Windows.Pending.Session F (Commands F)

def fetch (F : Type) : Held.Online.Client F (Commands F) :=
  .pair (.seq .snd .fst) (.seq (.pair (.seq .snd .fst) .fst) .get)

variable {x : Tape F}

theorem fetched : (Held.Online.whole (fetch F) x i).1.1 = x.2.1 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem message : Held.Online.request (fetch F) x i = x.2.1 i := by
  change (Held.Online.whole (fetch F) x i).1.1 i = _
  rw [fetched]

theorem auxiliary : (Held.Online.call (fetch F) x i).2 = 1 := rfl

theorem tape_time : Held.Online.outside (fetch F) x = x.1.2.2 := by
  simp [Held.Online.outside,auxiliary]

theorem actual_charge : Held.Online.cost δ (Held.Online.live (fetch F) x i)
    x.1.2.1 (2*c) (Held.Online.prior (fetch F) x i) (x.2.1 i) ≤
    Held.Online.price δ (fetch F) x c i := by
  rw [Held.Online.price,message]
  exact le_add_of_nonneg_left (by positivity)

theorem delivery (e : Held.Online.LegalRun (fetch F) x c) (l : i < x.1.2.2) :
    Held.Online.issue (Held.Online.live (fetch F) x i) x.1.2.1
      (Held.Online.prior (fetch F) x i) (x.2.1 i) =
      ((Held.Online.whole (fetch F) x (i+1)).1.2,Held.Online.live (fetch F) x (i+1)) := by
  rw [← message (x:=x)]
  exact Prod.ext (e.response_eq l) rfl

theorem next_stamp :
    Windows.Pending.stamp x.1.2.1 (Held.Online.marker (x.2.1 i)) =
      Held.Online.prior (fetch F) x (i+1) := by
  rw [← message (x:=x)];rfl

end

/-! One driver sees both replies. Its selections, including the routing and the deadline, are produced by finite code. A combined iteration reads the current frame for the clock call and commits the board operation for the next iteration. -/
section

abbrev Input (F S : Type) := Windows.Pending.Session F S × Initial
abbrev Request (F S : Type) := S × Held.Online.Command F × Relay.Order
abbrev Driver (F S : Type) :=
  Code F (ℕ × S × Held.Answers F × Relay.Value) (Request F S)

structure History (F S : Type) where
  input : Input F S
  control : Mem S
  cmds : Commands F
  orders : Mem Relay.Order
  reference : Mem (Front.Drive F)
  copies : ℕ

namespace History
variable (h : History F S)

end History

end

/-! Movement checks on an explicit unbuffered table suffice for all clock calls. No condition on the pending arrays or held directions appears in the movement test. -/
section
variable {D : Driver F S} {h : History F S} {hs : I → History F S} {js : I → ℕ}

open Relay

def Test (u : Plan) (s : Status) (q : Order) (a : Front.Drive F) (n : ℕ) (B : Grid F) :=
  if tag q = 0 then
    (interval q).2 ≤ sources u (dir q) ∧ Rate (rate q) ∧
      SameActive u s.2.1 (retune s.2.1 (dir q) (interval q) (rate q))
  else if tag q = 1 then
    axis q < sources u (dir q) ∧ Rate (rate q) ∧
      (rate q = -1 ↔ s.2.1 (dir q) (axis q) ≠ -1)
  else if tag q = 2 then
    shape u a ∧ Same u s.1 (frontPrice a) ∧ Same u s.2.1 (frontSpeed a) ∧
    stop q = deadline a ∧ deadline a ≤ s.2.2 ∧ Common u (frontPrice a) (frontSpeed a) a.2.1 ∧
    0 < delta a ∧ WithinBoard u (routes q) n ∧ Agrees u a (routed (routes q) B)
  else axis q < sources u (dir q)

end

end NR53.Alarm.Pilot
