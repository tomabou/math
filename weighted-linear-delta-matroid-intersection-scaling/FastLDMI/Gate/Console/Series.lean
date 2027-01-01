import FastLDMI.Gate.Console.Command

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate.Control
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry Console
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 430000

variable {Γ A B K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "Pg" => Raw.Page m i K
variable {p : Bank m i K}
variable [Field K] [DecidableEq K] {b : Book p}

variable {R : (Fin i → ℤ) → Global.Packet (Tips m i) (Fin i) K → Prop}
    {W : Listing.Instruction b → Prop}

variable {h : 0 < m}

theorem activity (s : Law b R W) {a : Activity m i K} {q : ProgramList b}
    (e : a.Run b h q)
    (ok : ∀ (t : HeapTree (Entry.Code.width m i) m) (r y : Pg), a = .command t r .batch y →
      ∃ u, r.extra = some u ∧ R r.digits (r.mem,u)) : Holds W q := by
  cases a with
  | one x =>
    change q = [.outer x] at e
    subst q
    exact s.one x
  | mount => exact s.routine (Console.start h) rfl e
  | tree => exact s.routine Console.forest rfl e
  | result => exact s.routine Console.bits rfl e
  | command t r a y =>
    exact s.issue t r a e (fun ha => ok t r y (by rw [ha]))

/-- Propagate the batch input invariant over the actual sequence of
activities and all of its issued instructions. -/
theorem series (s : Law b R W) {acts : List (Activity m i K)} {q : ProgramList b}
    (e : Console.Series b h acts q)
    (u : ∀ (t : HeapTree (Entry.Code.width m i) m) (r y : Pg), .command t r .batch y ∈ acts →
      ∃ v, r.extra = some v ∧ R r.digits (r.mem,v)) : ∀ w ∈ q, W w := by
  induction e with
  | nil =>
    intro w hw
    cases hw
  | @cons x l left right first _ ih =>
    have a : Holds W left := activity s first (fun t r y eqn => u t r y (List.mem_cons.mpr (.inl eqn.symm)))
    exact a.append (ih (fun t r y k => u t r y (List.mem_cons.mpr (.inr k))))

end
end FastLDMI.Gate.Control
